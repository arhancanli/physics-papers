#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all numerical tests of the paper, one thread, below 250 MB, about half a minute.
# Needs numpy and scipy. The last line must be RESULT ALL PASSED. This does not verify the proofs, which are in the paper.
# The figure: PYTHON boltzmann.py lorenz.pdf   (needs matplotlib as well)
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
for p in bounds boltzmann; do
  "$PY" -B "$H/$p.py" > "$O/$p.log" 2>&1 || bad $p
  tail -1 "$O/$p.log" | grep -q "^RESULT ALL PASSED$" || bad "last line of $p"
  if grep -qE "BROKEN|Traceback|nan" "$O/$p.log"; then bad "a test broke in $p"; fi
done
[ "$(grep -c '^ok ' "$O/bounds.log")" = 14 ] || bad "number of tests in bounds"
[ "$(grep -c '^ok ' "$O/boltzmann.log")" = 13 ] || bad "number of tests in boltzmann"
[ "$(cat "$O/bounds.log" "$O/boltzmann.log" | grep -c '^ok .*(must fail)')" = 6 ] || bad "number of controls"
echo "passed: 27 tests, 6 of them controls that must fail"; echo "RESULT ALL PASSED"
