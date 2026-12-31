#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all tests of Section 7: about a minute, one thread, below 280 MB.
# Needs numpy. The last line must be RESULT ALL PASSED. This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
"$PY" -B "$H/omnigenity.py" > "$O/omnigenity.log" 2>&1 || bad omnigenity
tail -1 "$O/omnigenity.log" | grep -q "^RESULT ALL PASSED$" || bad "last line"
[ "$(grep -c '^ok ' "$O/omnigenity.log")" = 17 ] || bad "number of tests"
# the six controls: fields or statements for which the property must fail
[ "$(grep -c '^ok .*(must fail)' "$O/omnigenity.log")" = 6 ] || bad "number of controls"
if grep -qE "BROKEN|Traceback|nan" "$O/omnigenity.log"; then bad "a test broke"; fi
echo "passed: omnigenity, 17 tests, 6 of them controls that must fail"; echo "RESULT ALL PASSED"
