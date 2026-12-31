#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      the proof of Theorem 3, the exact counterexamples, all numbers and tests: about three minutes, one thread, below 280 MB.
# Needs numpy and scipy. The last line must be RESULT ALL PASSED. Theorems 1 and 2 are proved in the paper, not by these programs.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; c=$2; shift 2; "$PY" -B "$H/$n.py" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"
  # controls: damaged statements must be refused, and none of them may be missing
  [ "$(grep -c '^CONTROL.*: refused$' "$O/$n.log")" = "$c" ] || bad "controls of $n"
  if grep -qE "ACCEPTED|FAIL|Traceback|nan" "$O/$n.log"; then bad "$n: a control was accepted or a test failed"; fi; echo "passed: $n, with $c controls refused"; }
run exact 2; run checks 3 3; run integrals 1; run paths 0; run certificate 6
[ "$(grep -c '| dim .* smallest margin' "$O/certificate.log")" = 16 ] || bad "one of the 16 cases is missing"
echo "RESULT ALL PASSED"
