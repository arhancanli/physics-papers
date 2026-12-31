#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      both programs, all controls and the comparison with the numbers of the theorems: some minutes, one thread, below 280 MB.
# PYTHON needs python-flint for balls.py; enclosures.py and compare.py use the standard library only. The last line must be RESULT ALL PASSED.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
T=$(mktemp -d) || exit 1; trap 'rm -rf "$T"' EXIT
for p in enclosures balls; do
  "$PY" -I -B "$H/$p.py" "$H/vectors.json" "$T/$p.json" > "$O/$p.log" 2>&1 || bad "$p"
  tail -1 "$O/$p.log" | grep -q "^RESULT ok" || bad "$p"; if grep -qE "REFUSED|NOT PROVED|Traceback|nan" "$O/$p.log"; then bad "$p"; fi
  : > "$O/$p-controls.log"
  for c in rho symmetry integral swap gap; do   # damaged statements must be refused, and none of the controls may be missing
    "$PY" -I -B "$H/$p.py" "$H/vectors.json" "$T/control.json" $c > "$T/control.log" 2>&1 || bad "$p: control $c did not run"
    grep -vE "^Z [4-9]|^Z 10" "$T/control.log" >> "$O/$p-controls.log"; grep -q "^CONTROL $c: refused$" "$T/control.log" || bad "$p: control $c was accepted"
  done
  [ "$(grep -c '^CONTROL.*: refused$' "$O/$p-controls.log")" = 5 ] || bad "controls of $p"; echo "passed: $p, with 5 controls refused"
done
"$PY" -I -B "$H/compare.py" "$T/balls.json" "$T/enclosures.json" > "$O/compare.log" 2>&1 || bad "compare"
tail -1 "$O/compare.log" | grep -q "^RESULT ok" || bad "compare"; if grep -qE "FAILED|Traceback|nan" "$O/compare.log"; then bad "compare"; fi; echo "passed: the numbers of the theorems, in both programs"
echo "RESULT ALL PASSED"
