#!/usr/bin/env python3
"""Standalone pure-integer verifier for witnesses and the BR(2, 9) <= 37 Farkas certificate.

Uses only the Python standard library. Rejects floating-point numbers, NaN/Inf,
and duplicate JSON keys. Cross-checks the shipped witness matrices against the
definitions in ../lean/ and runs hostile negative controls on every trust boundary.
"""

from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import json
import re
import sys

CERT_DIR = Path(__file__).resolve().parent
REPO_ROOT = CERT_DIR.parent
WITNESS_DIR = CERT_DIR / "witnesses"
LEAN_DIR = REPO_ROOT / "lean"
CERT_PATH = CERT_DIR / "exact_flow_cert_br27_br29.json"


class VerificationError(ValueError):
    pass


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def check_witness_matrix(rows, n: int, t: int):
    require(
        len(rows) == n and all(re.fullmatch(r"[01]{%d}" % n, s) for s in rows),
        f"malformed {n}x{n} binary matrix",
    )
    red = [int(s[::-1], 2) for s in rows]
    red_max = max((p & q).bit_count() for p, q in combinations(red, 2))
    require(red_max < 2, f"red K_(2,2) detected (max common red = {red_max})")

    blue_max = 0
    subsets_checked = 0
    for chosen in combinations(red, t):
        union = 0
        for bitset in chosen:
            union |= bitset
        common_blue = n - union.bit_count()
        if common_blue > blue_max:
            blue_max = common_blue
        require(common_blue < t, f"blue K_({t},{t}) detected (common blue = {common_blue})")
        subsets_checked += 1
    require(subsets_checked == comb(n, t), "subset coverage mismatch")
    red_edges = sum(x.bit_count() for x in red)

    # Inclusion-maximality check: test whether any blue entry (0) can be
    # flipped to red (1) without creating a red K_(2,2).
    addable_red = 0
    for i in range(n):
        row_i = red[i]
        for j in range(n):
            if (row_i >> j) & 1:
                continue
            bit_j = 1 << j
            creates_k22 = any(
                r != i and (red[r] & bit_j) and (row_i & red[r])
                for r in range(n)
            )
            if not creates_k22:
                addable_red += 1

    return {
        "red_edges": red_edges,
        "row_pairs": comb(n, 2),
        "red_max": red_max,
        "subsets": subsets_checked,
        "blue_max": blue_max,
        "addable_red": addable_red,
    }


def extract_lean_matrix(n: int):
    if n == 18:
        lean_path = LEAN_DIR / "BR26Lower.lean"
        require(lean_path.is_file(), "missing required Lean comparison file: lean/BR26Lower.lean")
        text = lean_path.read_text(encoding="utf-8")
        section = text.split("namespace Witness18")[1]
        match = re.search(
            r"def row .*?:=\s*\[([\d,\s]+)\]\[i\]\?\.getD 0\s+"
            r"def matrix : Matrix := fun i j => !\(row i\)\.testBit j",
            section,
        )
        require(match is not None, "could not parse Witness18.matrix")
        blue_masks = [int(x.strip()) for x in match.group(1).split(",")]
        return [
            "".join(str(1 - ((mask >> j) & 1)) for j in range(n))
            for mask in blue_masks
        ]
    fname, defname = ("Ramsey.lean", "pg") if n == 31 else ("BR27Lower.lean", "matrix")
    lean_path = LEAN_DIR / fname
    require(lean_path.is_file(), f"missing required Lean comparison file: lean/{fname}")
    text = lean_path.read_text(encoding="utf-8")
    match = re.search(
        r"^def "
        + defname
        + r" : Matrix := fun i j => \[([\d,]+)\]\.contains \(\(j\+"
        + str(n)
        + r"-i\)%"
        + str(n)
        + r"\)$",
        text,
        re.M,
    )
    require(match is not None, f"could not parse {fname}:{defname}")
    offsets = {int(x) for x in match.group(1).split(",")}
    return [
        "".join("1" if (j - i) % n in offsets else "0" for j in range(n))
        for i in range(n)
    ]


def verify_all_witnesses():
    specs = [
        ("w6_18.txt", 18, 6, False, 78),
        ("best18_79.txt", 18, 6, True, 79),
        ("w7_24.txt", 24, 7, True, 120),
        ("w8_31.txt", 31, 8, True, 186),
    ]
    results = {}
    for filename, n, t, match_lean, expected_edges in specs:
        path = WITNESS_DIR / filename
        require(path.is_file(), f"missing witness file {filename}")
        rows = path.read_text(encoding="ascii").splitlines()
        stats = check_witness_matrix(rows, n, t)
        require(
            stats["red_edges"] == expected_edges,
            f"{filename}: expected {expected_edges} red edges, got {stats['red_edges']}",
        )
        require(
            stats["addable_red"] == 0,
            f"{filename}: witness is not inclusion-maximal ({stats['addable_red']} addable red edges)",
        )
        if match_lean:
            require(LEAN_DIR.is_dir(), "missing required lean/ directory for witness comparison")
            lean_rows = extract_lean_matrix(n)
            require(rows == lean_rows, f"{filename} differs from Lean definition")
            lean_tag = "Lean bit-exact, maximal"
        else:
            lean_tag = "additional clean maximal witness"
        results[filename] = (rows, stats)
        print(
            f"WITNESS PASS {filename:14s} ({n}x{n}, t={t}) "
            f"edges={stats['red_edges']:3d} max_red={stats['red_max']} "
            f"subsets={stats['subsets']:9d} max_blue={stats['blue_max']} "
            f"addable_red={stats['addable_red']} "
            f"[{lean_tag}] sha256={digest(path)[:16]}..."
        )
    return results


def min_sq_sum(k: int, e: int) -> int:
    q, r = divmod(e, k)
    return k * q * q + r * (2 * q + 1)


@cache
def zarankiewicz_cap(m: int, n: int) -> int:
    if min(m, n) < 2:
        return m * n
    e = min(
        m * n,
        m * zarankiewicz_cap(m - 1, n) // (m - 1),
        n * zarankiewicz_cap(m, n - 1) // (n - 1),
    )
    while min_sq_sum(m, e) - e > n * (n - 1) or min_sq_sum(n, e) - e > m * (m - 1):
        e -= 1
    return e


def transpose_state(q):
    m, n, a, b = q
    return n, m, b, a


def lookup_lower(proved, q) -> int:
    m, n, a, b = q
    if m < a or n < b:
        return 0
    if a == 1:
        return m * (n - b + 1)
    if b == 1:
        return n * (m - a + 1)
    return proved.get(min(q, transpose_state(q)), 0)


def feasible_classes(proved, q, e: int, opp_min: int):
    m, n, a, b = q
    lo_d = max(0, e - zarankiewicz_cap(m - 1, n))
    hi_d = min(n, e - lookup_lower(proved, (m - 1, n, a, b)))
    keep = {}
    for d in range(lo_d, hi_d + 1):
        lo_x = max(d, d * opp_min, e - zarankiewicz_cap(m - 1, n - d))
        hi_x = min(d + m - 1, e - lookup_lower(proved, (m - 1, n - d, a - 1, b)))
        if lo_x <= hi_x:
            keep[d] = (lo_x, hi_x)
    return keep


def stabilized_domains(proved, q, e: int):
    prev_r = 0
    prev_c = 0
    while True:
        r_dom = feasible_classes(proved, q, e, prev_c)
        if not r_dom:
            return {}, {}
        c_dom = feasible_classes(proved, transpose_state(q), e, min(r_dom))
        if not c_dom:
            return {}, {}
        cur_r, cur_c = min(r_dom), min(c_dom)
        if (prev_r, prev_c) == (cur_r, cur_c):
            return r_dom, c_dom
        prev_r, prev_c = cur_r, cur_c


def dp_feasible(m: int, n: int, e: int, row_dom) -> bool:
    low_d, high_d = min(row_dom), max(row_dom)
    if e < low_d * m or e > high_d * m:
        return False
    best = {0: 0}
    for rem in reversed(range(m)):
        min_reach = e - high_d * rem
        max_reach = e - low_d * rem
        nxt = {}
        for sofar, val in best.items():
            for d, (_, hi_x) in row_dom.items():
                nxt_sum = sofar + d
                if min_reach <= nxt_sum <= max_reach:
                    cand = val + hi_x
                    if cand > nxt.get(nxt_sum, -1):
                        nxt[nxt_sum] = cand
        best = nxt
    return best.get(e, -1) >= min_sq_sum(n, e)


def check_farkas_dual(m: int, n: int, e: int, row_dom, col_dom, dual):
    require(isinstance(dual, dict) and set(dual) == {"y_eq", "y_ub"}, "invalid dual keys")
    y_eq = dual["y_eq"]
    y_ub = dual["y_ub"]
    require(isinstance(y_eq, list) and isinstance(y_ub, list), "dual vectors must be lists")
    k = len(row_dom) + len(col_dom)
    require(len(y_eq) == 4 + k and len(y_ub) == 2 + 2 * k, "dual dimension mismatch")
    require(
        all(type(v) is int for v in y_eq + y_ub) and min(y_ub) >= 0,
        "dual weights must be exact integers with y_ub >= 0",
    )

    coeffs = Counter()
    rhs = (
        m * y_eq[0]
        + e * y_eq[1]
        + n * y_eq[2]
        + e * y_eq[3]
        + comb(n, 2) * y_ub[0]
        + comb(m, 2) * y_ub[1]
    )
    idx = 0
    for side, dom, opp in ((0, row_dom, col_dom), (1, col_dom, row_dom)):
        for d, (lo_x, hi_x) in dom.items():
            bal = y_eq[4 + idx]
            u_hi = y_ub[2 + 2 * idx]
            u_lo = y_ub[3 + 2 * idx]
            idx += 1
            v_key = ("count", side, d)
            coeffs[v_key] += y_eq[2 * side] + d * y_eq[2 * side + 1] + comb(d, 2) * y_ub[side]
            coeffs[v_key] += -d * bal - hi_x * u_hi + lo_x * u_lo
            for h in opp:
                f_key = ("flow", d, h) if side == 0 else ("flow", h, d)
                coeffs[f_key] += bal + h * (u_hi - u_lo)

    require(rhs < 0, f"Farkas RHS is not strictly negative: {rhs}")
    min_coeff = min(coeffs.values())
    require(min_coeff >= 0, f"negative variable coefficient: {min_coeff}")
    return rhs, len(coeffs)


def _unique_pairs(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate JSON key rejected")
    return obj


def _reject_float(token):
    raise VerificationError(f"non-integer JSON literal rejected: {token}")


def load_certificate():
    return json.loads(
        CERT_PATH.read_bytes(),
        parse_float=_reject_float,
        parse_constant=_reject_float,
        object_pairs_hook=_unique_pairs,
    )


def replay_certificate(data, verbose=True):
    require(
        isinstance(data, dict)
        and set(data) == {"max_dim", "claims", "farkas_duals"}
        and type(data["max_dim"]) is int
        and data["max_dim"] == 37,
        "invalid certificate header",
    )
    duals = dict(data["farkas_duals"])
    proved = {}
    stats = Counter()
    impossible_count = 0
    total_coeffs = 0
    max_rhs = None
    target = (37, 37, 9, 9)

    for claim in data["claims"]:
        require(
            isinstance(claim, list)
            and len(claim) == 5
            and all(type(x) is int for x in claim),
            f"malformed claim {claim}",
        )
        m, n, a, b, bound = claim
        q = (m, n, a, b)
        require(
            2 <= a <= m <= 37
            and 2 <= b <= n <= 37
            and q <= transpose_state(q)
            and q not in proved
            and 0 < bound <= 10000,
            f"out-of-range or duplicate claim {claim}",
        )
        start_e = max(
            (m * lookup_lower(proved, (m - 1, n, a, b)) + m - 2) // (m - 1),
            (n * lookup_lower(proved, (m, n - 1, a, b)) + n - 2) // (n - 1),
        )
        cap_mn = zarankiewicz_cap(m, n)
        stop_e = min(bound - 1, cap_mn)
        for e in range(start_e, stop_e + 1):
            r_dom, c_dom = stabilized_domains(proved, q, e)
            key = f"{m},{n},{a},{b},{e}"
            if key in duals:
                require(bool(r_dom and c_dom), f"dual supplied for empty domain {key}")
                rhs, n_vars = check_farkas_dual(m, n, e, r_dom, c_dom, duals.pop(key))
                max_rhs = rhs if max_rhs is None else max(max_rhs, rhs)
                total_coeffs += n_vars
                reason = "dual"
            elif not r_dom or not c_dom:
                reason = "empty"
            elif min(r_dom) * m > e or min(c_dom) * n > e:
                reason = "minimum"
            elif not dp_feasible(m, n, e, r_dom) or not dp_feasible(n, m, e, c_dom):
                reason = "dp"
            else:
                raise VerificationError(f"unproved state {key}")
            stats[reason] += 1
        proved[q] = bound
        if bound > cap_mn:
            impossible_count += 1

    require(not duals, f"{len(duals)} unused Farkas duals remain")
    require(lookup_lower(proved, target) > zarankiewicz_cap(37, 37), "target (37,37,9,9) not refuted")
    require(lookup_lower(proved, (24, 21, 6, 7)) > zarankiewicz_cap(24, 21), "subtarget (24,21,6,7) not refuted")
    require(len(proved) == 14038 and stats["dual"] == 485, "unexpected proof inventory")
    require(total_coeffs == 9863 and impossible_count == 2037, "unexpected certificate totals")
    if verbose:
        print(
            f"CERTIFICATE PASS claims={len(proved)} duals={stats['dual']} "
            f"coeffs={total_coeffs} impossible={impossible_count} "
            f"cap(37,37)={zarankiewicz_cap(37,37)} max_rhs={max_rhs} "
            f"exclusions={dict(stats)} sha256={digest(CERT_PATH)[:16]}..."
        )
    return {
        "claims": len(proved),
        "duals": stats["dual"],
        "coeffs": total_coeffs,
        "impossible": impossible_count,
        "max_rhs": max_rhs,
        "exclusions": dict(stats),
    }


def expect_reject(label: str, fn):
    try:
        fn()
    except VerificationError as exc:
        print(f"CONTROL REJECT [{label}]: {exc}")
        return
    raise AssertionError(f"HOSTILE CONTROL ACCEPTED: {label}")


def run_negative_controls(witness_results):
    # 1. Planted red K_(2,2) in 31x31 witness
    w31 = list(witness_results["w8_31.txt"][0])
    assert w31[0][2] == "0"
    w31[0] = w31[0][:2] + "1" + w31[0][3:]
    expect_reject("planted red K_(2,2) in w8_31", lambda: check_witness_matrix(w31, 31, 8))

    # 2. Planted blue K_(6,6) by zeroing a 6x6 subblock of best18_79
    w18 = list(witness_results["best18_79.txt"][0])
    for r in range(6):
        w18[r] = "000000" + w18[r][6:]
    expect_reject("planted blue K_(6,6) in best18_79", lambda: check_witness_matrix(w18, 18, 6))

    # 3. Malformed matrix row width
    bad_rows = list(witness_results["w6_18.txt"][0])
    bad_rows[0] = bad_rows[0] + "0"
    expect_reject("malformed row width", lambda: check_witness_matrix(bad_rows, 18, 6))

    # 4. Float rejection in JSON parser
    expect_reject(
        "floating-point literal in JSON",
        lambda: json.loads('{"x": 1.0}', parse_float=_reject_float, parse_constant=_reject_float),
    )

    # 5. Duplicate JSON key rejection
    expect_reject(
        "duplicate JSON key",
        lambda: json.loads('{"a": 1, "a": 2}', object_pairs_hook=_unique_pairs),
    )

    # 6. Sign flip in Farkas equality weight
    data = load_certificate()
    key = "33,37,9,9,201"
    data["farkas_duals"][key]["y_eq"][0] *= -1
    expect_reject("Farkas equality sign flip", lambda: replay_certificate(data, verbose=False))

    # 7. Negative Farkas inequality weight
    data = load_certificate()
    data["farkas_duals"][key]["y_ub"][0] = -1
    expect_reject("negative Farkas inequality weight", lambda: replay_certificate(data, verbose=False))

    # 8. Boolean disguised as integer in Farkas weight
    data = load_certificate()
    data["farkas_duals"][key]["y_ub"][0] = True
    expect_reject("boolean in integer dual vector", lambda: replay_certificate(data, verbose=False))

    # 9. Missing Farkas dual
    data = load_certificate()
    del data["farkas_duals"][key]
    expect_reject("missing Farkas dual", lambda: replay_certificate(data, verbose=False))

    # 10. Inflated first claim
    data = load_certificate()
    data["claims"][0][-1] += 1
    expect_reject("inflated first claim", lambda: replay_certificate(data, verbose=False))

    # 11. Missing target (37, 37, 9, 9)
    data = load_certificate()
    data["claims"].pop()
    expect_reject("missing target (37,37,9,9)", lambda: replay_certificate(data, verbose=False))

    print("ALL 11 HOSTILE NEGATIVE CONTROLS REJECTED AS EXPECTED.")


def main():
    witness_results = verify_all_witnesses()
    replay_certificate(load_certificate(), verbose=True)
    run_negative_controls(witness_results)
    print("FULL VERIFICATION COMPLETE: 100% PASS.")


if __name__ == "__main__":
    main()
