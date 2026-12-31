#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      the certified constants (Theorem 1), by two programs, a third program as a control, and damaged inputs that must be refused.
# Needs numpy and python-flint. One thread, below 280 MB. The last line must be RESULT ALL PASSED. Theorems 2 and 3 are proved in the paper, not by these programs.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
for l in 2 1; do
  "$PY" -B "$H/bounds_exact.py" 32 $l > "$O/exact_$l.log" 2>&1 || bad "bounds_exact $l"; echo "ran: bounds_exact, sector $l"
  "$PY" -B "$H/bounds_arb.py" 32 $l > "$O/arb_$l.log" 2>&1 || bad "bounds_arb $l"; echo "ran: bounds_arb, sector $l"
  "$PY" -B "$H/third.py" 12 $l 24 > "$O/third_$l.log" 2>&1 || bad "third $l"; echo "ran: third, sector $l"
  # controls: a damaged matrix entry must be refused by both programs
  for p in exact arb; do if "$PY" -B "$H/bounds_$p.py" 3 $l damage > "$O/damage_${p}_$l.log" 2>&1; then bad "damage accepted by bounds_$p, sector $l"; fi
    grep -q "^REFUSED" "$O/damage_${p}_$l.log" || bad "damage test of bounds_$p, sector $l"; echo "CONTROL damaged input, bounds_$p, sector $l: refused"; done; done
[ "$(grep -h -c 'differ: 0 of' "$O"/exact_*.log | paste -sd+ - | bc)" = 2 ] || bad "matrix of program 1"
[ "$(grep -h -c 'violated 0' "$O"/exact_*.log "$O"/arb_*.log | paste -sd+ - | bc)" = 4 ] || bad "spare moments or eigenvalues"
"$PY" -B "$H/compare.py" "$O" > "$O/compare.log" 2>&1; tail -1 "$O/compare.log" | grep -q "^RESULT ok" || bad "compare"
[ "$(grep -c '^CONTROL.*: refused$' "$O/compare.log")" = 2 ] || bad "controls of compare"
if grep -qE "ACCEPTED|FAIL|Traceback|nan" "$O"/*.log; then bad "a log contains a failure"; fi
echo "RESULT ALL PASSED"
