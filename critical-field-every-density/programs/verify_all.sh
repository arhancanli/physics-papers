#!/bin/sh
# usage: sh verify_all.sh [python] [logs]
#   without "logs": runs all eight programs one after the other, then compares the results with the paper
#   with "logs":    only compares the reference logs in logs/ with the paper (seconds)
# A missing interpreter, a crashed program, a failed test, a control that does not fail, or a number that differs from the paper
# ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
[ "$("$PY" -c 'print(6*7)' 2>/dev/null)" = 42 ] || fail "'$PY' does not run Python code"
"$PY" -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy and scipy is needed (requirements.txt)"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"; MODE=reference
if [ "${2:-}" != logs ]; then
  LOGS="${OUT:-$DIR/out}"; MODE=new; mkdir -p "$LOGS" || fail "cannot write $LOGS"
  for t in one_descent one_inequalities one_boxes one_interactions one_reference two_copies two_comparison two_controls; do
    echo "running $t"; rm -f "$LOGS/$t.log"
    "$PY" -I -B "$DIR/$t.py" > "$LOGS/$t.log" 2>&1 || { tail -5 "$LOGS/$t.log" >&2; fail "$t"; }
  done
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" $MODE || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the check accepted a changed number"
echo "ALL VERIFIED"
