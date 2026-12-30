#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"

echo "=== Lean toolchain ==="
lean --version
lake --version

echo "=== Scanning all 18 production Lean modules for forbidden tokens ==="
python3 - "$SCRIPT_DIR" <<'PY'
import pathlib, re, sys

root = pathlib.Path(sys.argv[1])
prod = sorted(p for p in root.glob("*.lean") if p.name != "AuditAxioms.lean")
assert len(prod) == 18, f"Expected 18 production modules, found {len(prod)}"
forbidden = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe|partial|axiom)\b")
hits = []
for p in prod:
    for idx, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
        if forbidden.search(line):
            hits.append(f"{p.name}:{idx}: {line.strip()}")
if hits:
    print("FORBIDDEN TOKEN DETECTED:")
    for h in hits:
        print(" ", h)
    sys.exit(1)
print(f"OK: 0 forbidden tokens across {len(prod)} production modules.")
PY

echo "=== Building with lake --wfail build ==="
LEAN_NUM_THREADS=2 lake --wfail build

echo "=== Auditing exported theorem types and axioms ==="
AXIOM_OUT="$(LEAN_NUM_THREADS=2 lake env lean -j2 AuditAxioms.lean)"
echo "$AXIOM_OUT"

python3 - "$AXIOM_OUT" <<'PY'
import sys

out = sys.argv[1]
expected = {
    "main_br_2_8_eq_32": "[propext, Classical.choice, Quot.sound]",
    "main_br_2_7_eq_25": "[propext, Classical.choice, Quot.sound]",
    "main_br_2_6_ge_19": "[propext, Classical.choice, Quot.sound]",
    "rect_24_21_6_7_unsat": "[propext, Classical.choice, Quot.sound]",
}
for name, ax in expected.items():
    needle = f"'{name}' depends on axioms: {ax}"
    if needle not in out:
        print(f"FAIL: missing exact axiom line: {needle}")
        sys.exit(1)
print("OK: All 4 audited theorems use strictly [propext, Classical.choice, Quot.sound].")
PY

if command -v leanchecker >/dev/null 2>&1; then
    echo "=== Running leanchecker --fresh Lab22Main ==="
    lake env leanchecker --fresh Lab22Main
    echo "OK: leanchecker replayed Lab22Main with exit code 0."
else
    echo "NOTE: leanchecker not found on PATH; skipping standalone kernel replay."
fi
