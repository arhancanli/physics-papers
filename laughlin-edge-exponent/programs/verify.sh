#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all numbers of Section 9 and all tests: about four minutes, one thread, below 280 MB.
# Needs numpy. The last line must be RESULT ALL PASSED. This does not verify the proofs.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; shift; "$PY" -B "$H/$n.py" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"; echo "passed: $n"; }
run exact; run identities; run sample "$O/exact.log"
# controls inside the programs: damaged data and wrong laws must be refused
[ "$(grep -c '^CONTROL.*equal to way B: False' "$O/exact.log")" = 2 ] || bad "controls of exact"
grep -q '^CONTROL exponent 2 instead of 3 at j=1: False' "$O/exact.log" || bad "controls of exact"
[ "$(grep -c '^ok .*CONTROL' "$O/identities.log")" = 9 ] || bad "controls of identities"; grep -q '^FAIL' "$O/identities.log" && bad "identities"
[ "$(grep -c '^CONTROL exponent 1 instead of 4' "$O/sample.log")" = 1 ] || bad "controls of sample"; echo "passed: controls"
echo "RESULT ALL PASSED"
