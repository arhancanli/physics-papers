#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      constants of the paper (two programs) and numerical tests: less than a minute, one thread, about 150 MB.
# Needs numpy and python-flint. The last line must be RESULT ALL PASSED.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
for n in momentum position inequalities; do "$PY" -B "$H/$n.py" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"; echo "passed: $n"; done
# the four inequalities must be certified by both programs, and all false versions must be refused or violated
for n in momentum position; do
  [ "$(grep -cE '^N [12] (upper|lower) bound True' "$O/$n.log")" = 4 ] || bad "inequalities of $n"
  [ "$(grep -c 'must be refused: False False' "$O/$n.log")" = 2 ] || bad "controls of $n"
done
[ "$(grep -cE 'false version violated +[1-9]' "$O/inequalities.log")" = 5 ] || bad "controls of inequalities"; echo "passed: controls"
echo "RESULT ALL PASSED"
