#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all tests of Section 6: about 10 seconds (measured: 6 seconds), one thread, below 100 MB.
# Needs numpy and scipy. The last line must be RESULT ALL PASSED. This does not verify the proof, which is in the paper; the Lean file is separate.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
for p in lemma_exact measured_pairs prandtl_check; do
  "$PY" -B "$H/$p.py" > "$O/$p.log" 2>&1 || bad $p
  tail -1 "$O/$p.log" | grep -q "^RESULT ALL PASSED$" || bad "last line of $p"
  if grep -qE "BROKEN|Traceback|nan" "$O/$p.log"; then bad "a test broke in $p"; fi
done
[ "$(grep -c '^ok ' "$O/lemma_exact.log")" = 3 ] || bad "tests of lemma_exact"
[ "$(grep -c '^ok ' "$O/prandtl_check.log")" = 17 ] || bad "tests of prandtl_check"
[ "$(cat "$O/lemma_exact.log" "$O/prandtl_check.log" | grep -c '^ok .*(must fail)')" = 6 ] || bad "number of controls"
# thirteen pairs: eleven are compatible with the bound; the two argon values of 2000 at 320 and 340 K must be reported as lying below the floor
[ "$(grep -c '^ok ' "$O/measured_pairs.log")" = 11 ] && [ "$(grep -c '^BELOW ' "$O/measured_pairs.log")" = 2 ] || bad "measured pairs"
echo "passed: 20 tests, 6 of them controls that must fail; 13 pairs of data compared, 2 below the floor"; echo "RESULT ALL PASSED"
