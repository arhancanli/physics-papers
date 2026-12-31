#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all numbers of Section 7 and all tests: about five minutes, one thread, below 280 MB.
# Needs numpy. The last line must be RESULT ALL PASSED. This does not verify the proofs, which are done by hand.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; shift; "$PY" -B "$H/$n.py" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"; echo "passed: $n"; }
run exact; run steps; run sample "$O/exact.log" 60; run mobile "$O/sample.log" 50
# controls inside the programs: damaged data and wrong laws must be refused, and none of them may be missing
[ "$(grep -c '^CONTROL.*damaged expansion = way B: False' "$O/exact.log")" = 3 ] || bad "controls of exact"
[ "$(grep -c '^CONTROL.*: refused' "$O/steps.log")" = 4 ] || bad "controls of steps"
[ "$(grep -c '^CONTROL.*: refused' "$O/sample.log")" = 4 ] || bad "controls of sample"
[ "$(grep -c '^CONTROL.*: refused' "$O/mobile.log")" = 2 ] || bad "controls of mobile"
grep -lE "ACCEPTED|^FAIL" "$O"/exact.log "$O"/steps.log "$O"/sample.log "$O"/mobile.log && bad "a control was accepted or a test failed"
echo "passed: controls"; echo "RESULT ALL PASSED"
