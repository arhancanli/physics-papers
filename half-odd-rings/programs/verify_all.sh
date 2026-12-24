#!/bin/sh
# usage: sh verify_all.sh [python] [logs]
#   without "logs": runs the four programs one after the other (about ten seconds, below 150 MB each), then compares the results with the paper
#   with "logs":    only compares the reference logs in logs/ with the paper
# A missing interpreter, a crashed program, a failed test, a control that does not fail, or a number that differs from the paper ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
"$PY" -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' || fail "Python 3.9 or later with numpy and scipy is needed (requirements.txt)"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS="${OUT:-$DIR/out}"; mkdir -p "$LOGS" || fail "cannot write $LOGS"
  for t in ring_levels dense_tests pairing_rings level_order; do
    echo "running $t"; "$PY" -I -B "$DIR/$t.py" > "$LOGS/$t.log" 2>&1 || { tail -5 "$LOGS/$t.log" >&2; fail "$t"; }
  done
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the check accepted a changed number"
echo "ALL VERIFIED"
