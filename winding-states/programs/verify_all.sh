#!/bin/sh
# usage: sh verify_all.sh [python] [logs]
#   without "logs": runs every program one after the other (below 300 MB each), then compares all results with the paper
#   with "logs":    only compares the reference logs in logs/ with the paper (seconds)
# A missing interpreter, a crashed program, a failed test, a control that does not fail, or a number that differs from the paper ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
[ "$("$PY" -c 'print(6*7)' 2>/dev/null)" = 42 ] || fail "'$PY' does not run Python code"
"$PY" -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' || fail "Python 3.9 or later with numpy and scipy is needed (requirements.txt)"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS="${OUT:-$DIR/out}"; mkdir -p "$LOGS" || fail "cannot write $LOGS"
  run() { n=$(basename "$1" .py); echo "running $n"; "$PY" -I -B "$DIR/$1" > "$LOGS/$n.log" 2>&1 || { tail -5 "$LOGS/$n.log" >&2; fail "$n"; }; }
  for t in table_one table_two tests/one_operators tests/one_labels tests/one_tail tests/two_winding tests/two_rotors4 tests/two_torus44 tests/two_action tests/two_grid; do run $t.py; done
  for t in partb_sizes_one partb_sizes_two tests/partb_one_cube tests/partb_two_operators tests/partb_two_saddle; do run $t.py; done # part B
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/partb_check.py" "$LOGS" || fail "a result on equal sides does not agree with the paper" # part B
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the check accepted a changed number"
echo "ALL VERIFIED"
