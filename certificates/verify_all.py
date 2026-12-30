#!/usr/bin/env python3
"""Standalone pure-integer verifier for witnesses and the BR(2, 9) <= 37 Farkas certificate.

Uses only the Python standard library. Rejects floating-point numbers, NaN/Inf,
booleans disguised as integers, and duplicate JSON keys. Cross-checks the shipped
witness matrices against the definitions in ../lean/, verifies SCOREBOARD.json
receipts, and runs -O-safe hostile negative controls on every trust boundary.
"""

import argparse
from collections import Counter
import copy
from functools import cache
from hashlib import sha256
from itertools import combinations
import json
from math import comb
from pathlib import Path
import re
import sys
import tempfile

CERT_DIR = Path(__file__).resolve().parent
REPO_ROOT = CERT_DIR.parent
WITNESS_DIR = CERT_DIR / "witnesses"
LEAN_DIR = REPO_ROOT / "lean"
CERT_PATH = CERT_DIR / "exact_flow_cert_br27_br29.json"
SCOREBOARD_PATH = REPO_ROOT / "SCOREBOARD.json"

WITNESS_SPECS = (
    ("w6_18.txt", 18, 6, False, 78),
    ("best18_79.txt", 18, 6, True, 79),
    ("w7_24.txt", 24, 7, True, 120),
    ("w8_31.txt", 31, 8, True, 186),
)


class VerificationError(ValueError):
    pass


def _require(cond, msg):
    if not cond:
        raise VerificationError(msg)


require = _require


def _is_exact_int(value) -> bool:
    return type(value) is int


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def _unique_pairs(pairs):
    obj = dict(pairs)
    _require(len(obj) == len(pairs), "duplicate JSON key rejected")
    return obj


def _reject_float(token):
    raise VerificationError(f"non-integer JSON literal rejected: {token}")


def _reject_constant(token):
    raise VerificationError(f"non-finite JSON constant rejected: {token}")


def loads_strict_json(raw):
    try:
        return json.loads(
            raw,
            parse_float=_reject_float,
            parse_constant=_reject_constant,
            object_pairs_hook=_unique_pairs,
        )
    except (json.JSONDecodeError, UnicodeDecodeError) as exc:
        raise VerificationError(f"malformed JSON: {exc}") from exc


def check_witness_matrix(rows, n: int, t: int):
    _require(_is_exact_int(n) and n >= 2, f"invalid matrix dimension n={n!r}")
    _require(_is_exact_int(t) and 2 <= t <= n, f"invalid blue clique target t={t!r}")
    _require(
        isinstance(rows, (list, tuple))
        and len(rows) == n
        and all(isinstance(s, str) and re.fullmatch(r"[01]{%d}" % n, s) for s in rows),
        f"malformed {n}x{n} binary matrix",
    )
    red = [int(s[::-1], 2) for s in rows]
    red_max = max((p & q).bit_count() for p, q in combinations(red, 2))
    _require(red_max < 2, f"red K_(2,2) detected (max common red = {red_max})")

    blue_max = 0
    subsets_checked = 0
    for chosen in combinations(red, t):
        union = 0
        for bitset in chosen:
            union |= bitset
        common_blue = n - union.bit_count()
        if common_blue > blue_max:
            blue_max = common_blue
        _require(common_blue < t, f"blue K_({t},{t}) detected (common blue = {common_blue})")
        subsets_checked += 1
    _require(subsets_checked == comb(n, t), "subset coverage mismatch")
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


def extract_lean_matrix(n: int, lean_dir: Path = LEAN_DIR):
    _require(_is_exact_int(n) and n in (18, 24, 31), f"unsupported Lean matrix dimension: {n!r}")
    if n == 18:
        lean_path = lean_dir / "BR26Lower.lean"
        _require(lean_path.is_file(), "missing required Lean comparison file: lean/BR26Lower.lean")
        text = lean_path.read_text(encoding="utf-8")
        parts = text.split("namespace Witness18")
        _require(len(parts) >= 2, "missing Witness18 namespace in lean/BR26Lower.lean")
        section = parts[1]
        match = re.search(
            r"def row .*?:=\s*\[([\d,\s]+)\]\[i\]\?\.getD 0\s+"
            r"def matrix : Matrix := fun i j => !\(row i\)\.testBit j",
            section,
        )
        _require(match is not None, "could not parse Witness18.matrix")
        blue_masks = [int(x.strip()) for x in match.group(1).split(",")]
        _require(
            len(blue_masks) == n and all(0 <= mask < (1 << n) for mask in blue_masks),
            "malformed Witness18 blue bitmasks",
        )
        return [
            "".join(str(1 - ((mask >> j) & 1)) for j in range(n))
            for mask in blue_masks
        ]
    fname, defname = ("Ramsey.lean", "pg") if n == 31 else ("BR27Lower.lean", "matrix")
    lean_path = lean_dir / fname
    _require(lean_path.is_file(), f"missing required Lean comparison file: lean/{fname}")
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
    _require(match is not None, f"could not parse {fname}:{defname}")
    offsets = {int(x) for x in match.group(1).split(",")}
    _require(bool(offsets) and all(0 <= x < n for x in offsets), f"invalid offsets in {fname}:{defname}")
    return [
        "".join("1" if (j - i) % n in offsets else "0" for j in range(n))
        for i in range(n)
    ]


def verify_witness_file(
    path: Path,
    n: int,
    t: int,
    match_lean: bool,
    expected_edges: int,
    lean_dir: Path = LEAN_DIR,
):
    _require(_is_exact_int(expected_edges) and expected_edges > 0, f"invalid expected_edges={expected_edges!r}")
    _require(path.is_file(), f"missing witness file {path.name}")
    try:
        rows = path.read_text(encoding="ascii").splitlines()
    except UnicodeDecodeError as exc:
        raise VerificationError(f"{path.name}: non-ASCII bytes in witness file") from exc
    stats = check_witness_matrix(rows, n, t)
    _require(
        stats["red_edges"] == expected_edges,
        f"{path.name}: expected {expected_edges} red edges, got {stats['red_edges']}",
    )
    _require(
        stats["addable_red"] == 0,
        f"{path.name}: witness is not inclusion-maximal ({stats['addable_red']} addable red edges)",
    )
    if match_lean:
        _require(lean_dir.is_dir(), "missing required lean/ directory for witness comparison")
        lean_rows = extract_lean_matrix(n, lean_dir=lean_dir)
        _require(rows == lean_rows, f"{path.name} differs from Lean definition")
        lean_tag = "Lean bit-exact, maximal"
    else:
        lean_tag = "additional clean maximal witness"
    return rows, stats, lean_tag


def verify_all_witnesses(witness_dir: Path = WITNESS_DIR, lean_dir: Path = LEAN_DIR, verbose: bool = True):
    results = {}
    for filename, n, t, match_lean, expected_edges in WITNESS_SPECS:
        path = witness_dir / filename
        rows, stats, lean_tag = verify_witness_file(
            path,
            n=n,
            t=t,
            match_lean=match_lean,
            expected_edges=expected_edges,
            lean_dir=lean_dir,
        )
        results[filename] = (rows, stats)
        if verbose:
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
    _require(
        _is_exact_int(m) and _is_exact_int(n) and _is_exact_int(e),
        "dual state parameters must be exact integers",
    )
    _require(isinstance(dual, dict) and set(dual) == {"y_eq", "y_ub"}, "invalid dual keys")
    y_eq = dual["y_eq"]
    y_ub = dual["y_ub"]
    _require(isinstance(y_eq, list) and isinstance(y_ub, list), "dual vectors must be lists")
    k = len(row_dom) + len(col_dom)
    _require(len(y_eq) == 4 + k and len(y_ub) == 2 + 2 * k, "dual dimension mismatch")
    _require(
        all(_is_exact_int(v) for v in y_eq)
        and all(_is_exact_int(v) for v in y_ub)
        and min(y_ub) >= 0,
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

    _require(bool(coeffs), "empty dual variable set")
    _require(rhs < 0, f"Farkas RHS is not strictly negative: {rhs}")
    min_coeff = min(coeffs.values())
    _require(min_coeff >= 0, f"negative variable coefficient: {min_coeff}")
    return rhs, len(coeffs)


def load_certificate(cert_path: Path = CERT_PATH):
    _require(cert_path.is_file(), f"missing certificate file: {cert_path.name}")
    return loads_strict_json(cert_path.read_bytes())


def replay_certificate(data, verbose=True, cert_path: Path = CERT_PATH):
    _require(
        isinstance(data, dict)
        and set(data) == {"max_dim", "claims", "farkas_duals"}
        and _is_exact_int(data["max_dim"])
        and data["max_dim"] == 37,
        "invalid certificate header",
    )
    _require(isinstance(data["claims"], list), "certificate claims must be a list")
    _require(
        isinstance(data["farkas_duals"], dict)
        and all(isinstance(k, str) for k in data["farkas_duals"]),
        "certificate farkas_duals must be a string-keyed dict",
    )
    duals = dict(data["farkas_duals"])
    proved = {}
    stats = Counter()
    impossible_count = 0
    total_coeffs = 0
    max_rhs = None
    target = (37, 37, 9, 9)

    for claim in data["claims"]:
        _require(
            isinstance(claim, list)
            and len(claim) == 5
            and all(_is_exact_int(x) for x in claim),
            f"malformed claim {claim}",
        )
        m, n, a, b, bound = claim
        q = (m, n, a, b)
        _require(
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
                _require(bool(r_dom and c_dom), f"dual supplied for empty domain {key}")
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

    _require(not duals, f"{len(duals)} unused Farkas duals remain")
    _require(lookup_lower(proved, target) > zarankiewicz_cap(37, 37), "target (37,37,9,9) not refuted")
    _require(lookup_lower(proved, (24, 21, 6, 7)) > zarankiewicz_cap(24, 21), "subtarget (24,21,6,7) not refuted")
    _require(len(proved) == 14038 and stats["dual"] == 485, "unexpected proof inventory")
    _require(total_coeffs == 9863 and impossible_count == 2037, "unexpected certificate totals")
    _require(max_rhs is not None and _is_exact_int(max_rhs) and max_rhs < 0, "invalid max_rhs")
    if verbose:
        print(
            f"CERTIFICATE PASS claims={len(proved)} duals={stats['dual']} "
            f"coeffs={total_coeffs} impossible={impossible_count} "
            f"cap(37,37)={zarankiewicz_cap(37,37)} max_rhs={max_rhs} "
            f"exclusions={dict(stats)} sha256={digest(cert_path)[:16]}..."
        )
    return {
        "claims": len(proved),
        "duals": stats["dual"],
        "coeffs": total_coeffs,
        "impossible": impossible_count,
        "max_rhs": max_rhs,
        "exclusions": dict(stats),
    }


def load_scoreboard(scoreboard_path: Path = SCOREBOARD_PATH):
    _require(scoreboard_path.is_file(), f"missing scoreboard file: {scoreboard_path.name}")
    return loads_strict_json(scoreboard_path.read_bytes())


def verify_scoreboard_data(scoreboard, witness_edges_by_file, cert_stats):
    _require(isinstance(scoreboard, dict), "SCOREBOARD.json must be a JSON object")
    deliverables = scoreboard.get("core_deliverables")
    _require(isinstance(deliverables, dict), "SCOREBOARD.json missing core_deliverables object")
    expected_keys = {"BR(2,7)_eq_25", "BR(2,8)_eq_32", "BR(2,6)_ge_19", "BR(2,9)_le_37"}
    _require(set(deliverables) == expected_keys, "SCOREBOARD.json core_deliverables keys mismatch")

    for key in sorted(expected_keys):
        entry = deliverables[key]
        _require(isinstance(entry, dict), f"SCOREBOARD.json {key} must be an object")
        _require(entry.get("status") == "PASS", f"SCOREBOARD.json {key} status is not PASS")

    br27 = deliverables["BR(2,7)_eq_25"]
    _require(
        br27.get("witness") == "certificates/witnesses/w7_24.txt"
        and _is_exact_int(br27.get("witness_edges"))
        and br27["witness_edges"] == witness_edges_by_file["w7_24.txt"]
        and _is_exact_int(br27.get("rect_certificate_claims"))
        and br27["rect_certificate_claims"] == 1837,
        "SCOREBOARD.json BR(2,7)_eq_25 fields mismatch",
    )

    br28 = deliverables["BR(2,8)_eq_32"]
    _require(
        br28.get("witness") == "certificates/witnesses/w8_31.txt"
        and _is_exact_int(br28.get("witness_edges"))
        and br28["witness_edges"] == witness_edges_by_file["w8_31.txt"],
        "SCOREBOARD.json BR(2,8)_eq_32 fields mismatch",
    )

    br26 = deliverables["BR(2,6)_ge_19"]
    br26_witnesses = br26.get("witnesses")
    _require(
        isinstance(br26_witnesses, list) and len(br26_witnesses) == 2,
        "SCOREBOARD.json BR(2,6)_ge_19 witnesses list mismatch",
    )
    seen_br26 = {}
    for item in br26_witnesses:
        _require(
            isinstance(item, dict)
            and isinstance(item.get("file"), str)
            and _is_exact_int(item.get("edges")),
            "SCOREBOARD.json BR(2,6)_ge_19 witness entry malformed",
        )
        _require(item["file"] not in seen_br26, "SCOREBOARD.json duplicate BR(2,6) witness entry")
        seen_br26[item["file"]] = item["edges"]
    _require(
        seen_br26 == {
            "certificates/witnesses/best18_79.txt": witness_edges_by_file["best18_79.txt"],
            "certificates/witnesses/w6_18.txt": witness_edges_by_file["w6_18.txt"],
        },
        "SCOREBOARD.json BR(2,6)_ge_19 witness counts mismatch",
    )

    br29 = deliverables["BR(2,9)_le_37"]
    _require(
        br29.get("certificate_file") == "certificates/exact_flow_cert_br27_br29.json"
        and _is_exact_int(br29.get("distinct_claims"))
        and br29["distinct_claims"] == cert_stats["claims"]
        and _is_exact_int(br29.get("farkas_duals"))
        and br29["farkas_duals"] == cert_stats["duals"]
        and _is_exact_int(br29.get("variable_coefficients"))
        and br29["variable_coefficients"] == cert_stats["coeffs"]
        and _is_exact_int(br29.get("impossible_instances"))
        and br29["impossible_instances"] == cert_stats["impossible"]
        and _is_exact_int(br29.get("floating_point_operations"))
        and br29["floating_point_operations"] == 0,
        "SCOREBOARD.json BR(2,9)_le_37 receipt mismatch",
    )


def verify_scoreboard(witness_results, cert_stats, scoreboard_path: Path = SCOREBOARD_PATH, verbose: bool = True):
    scoreboard = load_scoreboard(scoreboard_path)
    witness_edges_by_file = {name: stats["red_edges"] for name, (_, stats) in witness_results.items()}
    verify_scoreboard_data(scoreboard, witness_edges_by_file, cert_stats)
    if verbose:
        print(f"SCOREBOARD PASS deliverables=4 sha256={digest(scoreboard_path)[:16]}...")
    return scoreboard


def expect_reject(label: str, fn):
    try:
        fn()
    except VerificationError as exc:
        print(f"CONTROL REJECT [{label}]: {exc}")
        return
    raise RuntimeError(f"HOSTILE CONTROL ACCEPTED: {label}")


def run_negative_controls(witness_results):
    # 1. Planted red K_(2,2) in 31x31 witness
    w31 = list(witness_results["w8_31.txt"][0])
    _require(w31[0][2] == "0", "unexpected fixture entry at w8_31[0][2]")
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
        lambda: loads_strict_json('{"x": 1.0}'),
    )

    # 5. Duplicate JSON key rejection
    expect_reject(
        "duplicate JSON key",
        lambda: loads_strict_json('{"a": 1, "a": 2}'),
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


def run_selftest():
    witness_results = {
        filename: (
            (WITNESS_DIR / filename).read_text(encoding="ascii").splitlines(),
            {"red_edges": expected_edges},
        )
        for filename, _, _, _, expected_edges in WITNESS_SPECS
    }
    run_negative_controls(witness_results)

    base_cert = load_certificate()
    cert_stats = replay_certificate(base_cert, verbose=False)
    base_scoreboard = load_scoreboard()
    expected_edges_by_file = {name: stats["red_edges"] for name, (_, stats) in witness_results.items()}
    verify_scoreboard_data(base_scoreboard, expected_edges_by_file, cert_stats)

    key = "33,37,9,9,201"
    extended = 0

    def check(label, fn):
        nonlocal extended
        expect_reject(label, fn)
        extended += 1

    # Strict JSON parser hardening controls
    check("JSON NaN constant", lambda: loads_strict_json('{"x": NaN}'))
    check("JSON Infinity constant", lambda: loads_strict_json('{"x": Infinity}'))
    check("JSON -Infinity constant", lambda: loads_strict_json('{"x": -Infinity}'))
    check("JSON overflowing float 1e999", lambda: loads_strict_json('{"x": 1e999}'))
    check("JSON overflowing float -1e999", lambda: loads_strict_json('{"x": -1e999}'))

    # Witness hardening controls
    bad_type_rows = list(witness_results["w6_18.txt"][0])
    bad_type_rows[0] = 0
    check("non-string row in witness matrix", lambda: check_witness_matrix(bad_type_rows, 18, 6))
    check("boolean dimension n in witness check", lambda: check_witness_matrix(["00", "00"], True, 2))

    with tempfile.TemporaryDirectory() as tmp:
        tmp_dir = Path(tmp)
        # Drop one red edge from w6_18.txt at (6, 11) (stays K_(2,2)-free and blue-K_(6,6)-free)
        # to directly exercise both expected_edges and inclusion-maximality rejections.
        w6_rows = list(witness_results["w6_18.txt"][0])
        _require(w6_rows[6][11] == "1", "unexpected fixture entry at w6_18[6][11]")
        w6_rows[6] = w6_rows[6][:11] + "0" + w6_rows[6][12:]
        nonmax_path = tmp_dir / "w6_18.txt"
        nonmax_path.write_text("\n".join(w6_rows) + "\n", encoding="ascii")
        check(
            "corrupted witness edge count",
            lambda: verify_witness_file(nonmax_path, 18, 6, False, 78),
        )
        check(
            "non-maximal witness rejected",
            lambda: verify_witness_file(nonmax_path, 18, 6, False, 77),
        )
        bad_bytes_path = tmp_dir / "bad_bytes.txt"
        bad_bytes_path.write_bytes(b"\xff\xfe\n")
        check(
            "non-ASCII bytes in witness file",
            lambda: verify_witness_file(bad_bytes_path, 18, 6, False, 78),
        )
        check(
            "missing witness file",
            lambda: verify_witness_file(tmp_dir / "missing.txt", 18, 6, False, 78),
        )

    # Certificate schema, type, and bound controls
    c = copy.deepcopy(base_cert)
    c["max_dim"] = True
    check("boolean max_dim in certificate", lambda: replay_certificate(c, verbose=False))

    c = copy.deepcopy(base_cert)
    c["extra_key"] = 1
    check("extra top-level key in certificate", lambda: replay_certificate(c, verbose=False))

    c = copy.deepcopy(base_cert)
    c["claims"] = {}
    check("non-list claims in certificate", lambda: replay_certificate(c, verbose=False))

    c = copy.deepcopy(base_cert)
    c["farkas_duals"] = []
    check("non-dict farkas_duals in certificate", lambda: replay_certificate(c, verbose=False))

    c = copy.deepcopy(base_cert)
    c["claims"][0][4] = True
    check("boolean bound in certificate claim", lambda: replay_certificate(c, verbose=False))

    c = copy.deepcopy(base_cert)
    c["claims"][0][4] = float("nan")
    check("NaN bound in certificate claim", lambda: replay_certificate(c, verbose=False))

    c = copy.deepcopy(base_cert)
    c["farkas_duals"][key]["y_eq"][0] = float("inf")
    check("Inf in Farkas dual vector", lambda: replay_certificate(c, verbose=False))

    c = copy.deepcopy(base_cert)
    c["farkas_duals"][key]["y_eq"].append(0)
    check("Farkas dual dimension mismatch", lambda: replay_certificate(c, verbose=False))

    c = copy.deepcopy(base_cert)
    c["farkas_duals"]["99,99,9,9,1"] = {"y_eq": [0], "y_ub": [0]}
    check("unused extra Farkas dual", lambda: replay_certificate(c, verbose=False))

    c = copy.deepcopy(base_cert)
    c["claims"].append(list(c["claims"][0]))
    check("duplicate claim in certificate", lambda: replay_certificate(c, verbose=False))

    # SCOREBOARD.json controls
    sb = copy.deepcopy(base_scoreboard)
    sb["core_deliverables"]["BR(2,7)_eq_25"]["witness_edges"] = 121
    check(
        "corrupted SCOREBOARD witness_edges",
        lambda: verify_scoreboard_data(sb, expected_edges_by_file, cert_stats),
    )

    sb = copy.deepcopy(base_scoreboard)
    sb["core_deliverables"]["BR(2,9)_le_37"]["floating_point_operations"] = False
    check(
        "boolean disguised as int in SCOREBOARD",
        lambda: verify_scoreboard_data(sb, expected_edges_by_file, cert_stats),
    )

    sb = copy.deepcopy(base_scoreboard)
    sb["core_deliverables"]["BR(2,9)_le_37"]["distinct_claims"] = 14039
    check(
        "corrupted SCOREBOARD distinct_claims",
        lambda: verify_scoreboard_data(sb, expected_edges_by_file, cert_stats),
    )

    sb = copy.deepcopy(base_scoreboard)
    sb["core_deliverables"]["BR(2,8)_eq_32"]["status"] = "FAIL"
    check(
        "non-PASS status in SCOREBOARD",
        lambda: verify_scoreboard_data(sb, expected_edges_by_file, cert_stats),
    )

    sb = copy.deepcopy(base_scoreboard)
    del sb["core_deliverables"]["BR(2,6)_ge_19"]
    check(
        "missing deliverable in SCOREBOARD",
        lambda: verify_scoreboard_data(sb, expected_edges_by_file, cert_stats),
    )

    print(f"SELFTEST PASS: 11 core + {extended} extended hardening controls rejected as expected.")


def parse_args(argv=None):
    parser = argparse.ArgumentParser(
        description="Standalone pure-integer verifier for bipartite Ramsey witnesses and certificates."
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run -O-safe negative controls covering witnesses, Farkas duals, JSON strictness, and SCOREBOARD.json.",
    )
    return parser.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)
    if args.selftest:
        run_selftest()
        return
    witness_results = verify_all_witnesses()
    cert_stats = replay_certificate(load_certificate(), verbose=True)
    verify_scoreboard(witness_results, cert_stats, verbose=True)
    run_negative_controls(witness_results)
    print("FULL VERIFICATION COMPLETE: 100% PASS.")


if __name__ == "__main__":
    main()
