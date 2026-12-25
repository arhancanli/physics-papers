#!/bin/bash
# Runs all programs and checks their RESULT lines, and runs two controls that MUST fail.  This does NOT verify the proofs in the paper.
# Needs Python 3.10 or newer; python-flint for the *_ball.py programs and test_chain.py, numpy for the others; a C compiler for static_box.c.
# About 5 minutes, one thread, below 150 MB.   Usage: ./verify.sh [python]     (optional: RUN="nice -n 10" ./verify.sh)
set -u
PY=${1:-python3}; RUN=${RUN:-}; cd "$(dirname "$0")/code" || exit 1; OUT=$(mktemp -d); export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1; bad=0
say() { echo "FAILED: see $OUT/$1.log"; bad=1; }
run() { n=${1%.py}; echo "== $1"; $RUN "$PY" -B "$1" > "$OUT/$n.log" 2>&1; c=$?
  if [ $c = 0 ] && grep "^RESULT" "$OUT/$n.log" | grep -q "$2" && ! grep -q "NOT PROVED\|NOT PASSED\|Traceback" "$OUT/$n.log"; then grep "^RESULT" "$OUT/$n.log"; else say "$n"; fi; }
control() { n=${1%.py}_control; echo "== $1 --control (must fail)"; $RUN "$PY" -B "$1" --control > "$OUT/$n.log" 2>&1; c=$?
  if [ $c = 1 ] && grep -q "^CONTROL not provable, as it must be" "$OUT/$n.log"; then echo "control fails, as it must"; else say "$n"; fi; }
echo "-- part of the proofs: rigorous rounding"
run cert_sum.py "ALL ROWS PROVED"
run cert_ball.py "ALL ROWS PROVED"
run const_ball.py "ALL ROWS PROVED"
run const_decimal.py "ALL ROWS PROVED"
run static_ball.py "PROVED (ball arithmetic)"
echo "-- controls: a wrong statement must not pass"
control const_ball.py
control static_ball.py
echo "-- checks and tests in ordinary floating point (no proofs)"
run static_box.py "PASSED"
echo "== static_box.c"
if command -v cc > /dev/null 2>&1; then
  if cc -O2 -o "$OUT/static_box" static_box.c -lm && $RUN "$OUT/static_box" > "$OUT/static_box_c.log" 2>&1 && grep -q "^RESULT static_box_c: PASSED" "$OUT/static_box_c.log"; then grep "^RESULT" "$OUT/static_box_c.log"; else say static_box_c; fi
else echo "skipped: no C compiler"; fi
run kill_test.py "PASS"
run two_sites.py "PASS"
run test_linear.py "PASS"
run test_static.py "PASS"
run test_chain.py "PASS"
run weak_coupling.py "ended"
run compare.py "ended"
if [ $bad = 0 ]; then echo "RESULT verify: all programs passed and both controls failed as they must (logs: $OUT)"; else echo "RESULT verify: FAILED"; exit 1; fi
