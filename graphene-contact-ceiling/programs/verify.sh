#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all numbers of the paper: about fifteen minutes, one thread, below 280 MB.
# Needs numpy, scipy and mpmath. The last line must be RESULT ALL PASSED. This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; c=$2; "$PY" -B "$H/$n.py" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"
  # controls: damaged statements must be refused, and none of them may be missing
  [ "$(grep -c '^CONTROL.*: refused$' "$O/$n.log")" = "$c" ] || bad "controls of $n"
  if grep -qE "ACCEPTED|FAIL|Traceback|nan" "$O/$n.log"; then bad "$n: a control was accepted or a test failed"; fi; echo "passed: $n, with $c controls refused"; }
run steps 2; run mixing 3; run search 1; run strip 4; run periods 3; run tuned 3; run uniform 1; run direct 1
echo "RESULT ALL PASSED"
