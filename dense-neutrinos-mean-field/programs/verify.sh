#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all numbers of Sections 8 and 9 and all tests: a few minutes, one thread, below 280 MB.
# Needs numpy and scipy. The last line must be RESULT ALL PASSED. This does not verify the proofs, which are on paper only.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; shift; "$PY" -B "$H/$n.py" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"; echo "passed: $n"; }
run rates; run identity; run fewmode "$O/fewmode.json"; run pairs "$O/pairs.json"
# controls inside the programs: damaged data and wrong laws must be refused, and none of them may be missing
[ "$(grep -c '^CONTROL.*: refused' "$O/identity.log")" = 1 ] || bad "controls of identity"
[ "$(grep -c '^CONTROL.*: refused' "$O/fewmode.log")" = 4 ] || bad "controls of fewmode"
[ "$(grep -c '^CONTROL.*: refused' "$O/pairs.log")" = 2 ] || bad "controls of pairs"
grep -lE "ACCEPTED|^FAIL|nan" "$O"/rates.log "$O"/identity.log "$O"/fewmode.log "$O"/pairs.log && bad "a control was accepted or a test failed"
echo "passed: controls"; echo "RESULT ALL PASSED"
