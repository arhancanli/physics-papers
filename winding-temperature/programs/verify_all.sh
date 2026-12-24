#!/bin/sh
# usage: sh verify_all.sh [python] [logs | PIECE]
#   without a second argument: runs every program one after the other (below 300 MB each), then compares all results with the paper
#   logs:   only compares the reference logs in logs/ with the paper (seconds)
#   PIECE:  runs one program (one_tables, two_tables, one_small, one_blocks, two_onesite, two_rotors5, two_montecarlo) and compares its log with the paper;
#           the logs of the others are taken from out/ if they are there, otherwise from logs/
# A missing interpreter, a crashed program, a failed test, a control that does not fail, or a number that differs from the paper ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"; MODE="${2:-all}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
[ "$("$PY" -c 'print(6*7)' 2>/dev/null)" = 42 ] || fail "'$PY' does not run Python code"
"$PY" -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' || fail "Python 3.9 or later with numpy and scipy is needed (requirements.txt)"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
ALL="one_tables two_tables tests/one_small tests/one_blocks tests/two_onesite tests/two_rotors5 tests/two_montecarlo"
LOGS="$DIR/logs"
if [ "$MODE" != logs ]; then
  LOGS="${OUT:-$DIR/out}"; mkdir -p "$LOGS" || fail "cannot write $LOGS"
  FOUND=no
  for t in $ALL; do
    n=$(basename "$t"); [ "$MODE" = all ] || [ "$MODE" = "$n" ] || continue
    FOUND=yes; echo "running $n"
    "$PY" -I -B "$DIR/$t.py" > "$LOGS/$n.log" 2>&1 || { tail -5 "$LOGS/$n.log" >&2; fail "$n"; }
  done
  [ $FOUND = yes ] || fail "unknown piece '$MODE'"
  for t in $ALL; do n=$(basename "$t"); [ -f "$LOGS/$n.log" ] || { echo "$n: reference log"; cp "$DIR/logs/$n.log" "$LOGS/$n.log" || fail "no log $n"; }; done
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the check accepted a changed number"
case "$MODE" in all) echo "ALL VERIFIED";; logs) echo "LOGS VERIFIED (no program was run again)";; *) echo "PIECE VERIFIED: $MODE";; esac
