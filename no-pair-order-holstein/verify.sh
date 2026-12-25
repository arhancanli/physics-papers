#!/bin/bash
# Runs all programs and checks their RESULT lines.  This does NOT verify the proofs in the paper.
# Needs Python 3.10 or newer; python-flint for cert_ball.py, numpy for the two tests.  About 5 minutes, one thread, below 110 MB.
# Usage: ./verify.sh [python]
set -u
PY=${1:-python3}; cd "$(dirname "$0")/code" || exit 1; OUT=$(mktemp -d); export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1; bad=0
run() { echo "== $1"; "$PY" -B "$1" > "$OUT/$1.log" 2>&1; if grep "^RESULT" "$OUT/$1.log" | grep -q "$2" && ! grep -q "NOT PROVED\|Traceback" "$OUT/$1.log"; then grep "^RESULT" "$OUT/$1.log"; else echo "FAILED: see $OUT/$1.log"; bad=1; fi; }
run cert_sum.py "ALL ROWS PROVED"
run cert_ball.py "ALL ROWS PROVED"
run kill_test.py "PASS"
run two_sites.py "PASS"
if [ $bad = 0 ]; then echo "RESULT verify: all programs passed (logs: $OUT)"; else echo "RESULT verify: FAILED"; exit 1; fi
