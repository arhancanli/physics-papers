#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all numbers of the paper: about 25 minutes, one thread, below 280 MB.
# Needs numpy and scipy. The last line must be RESULT ALL PASSED. This tests the calculations inside the model, not the model.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; c=$2; shift 2; "$PY" -B "$H/$n.py" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"
  # controls: wrong statements must be refused, and none of them may be missing
  [ "$(grep -c '^CONTROL.*: refused$' "$O/$n.log")" = "$c" ] || bad "controls of $n"
  if grep -qwE "ACCEPTED|FAIL|Traceback|nan" "$O/$n.log"; then bad "$n: a control was accepted or a test failed"; fi; echo "passed: $n, with $c controls refused"; }
run strip 2; run device 2; run puddles 2 "$O/device.log"; run checks 3
echo "RESULT ALL PASSED"
