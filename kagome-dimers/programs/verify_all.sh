#!/bin/sh
# usage: sh verify_all.sh [python] [logs]
#   without "logs": runs both programs and their controls one after the other (time and memory: README.md), then compares the results with the paper
#   with "logs":    only compares the reference logs in logs/ with the paper (seconds)
# A missing interpreter or package, a crashed program, a failed test, a control that is not refused, or a number that differs from the paper ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
[ $# -le 2 ] || fail "too many arguments"
[ -z "${2:-}" ] || [ "$2" = logs ] || fail "unknown mode '$2'"
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
[ "$("$PY" -c 'print(6*7)' 2>/dev/null)" = 42 ] || fail "'$PY' does not run Python code"
"$PY" -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy and scipy is needed (requirements.txt)"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 MKL_NUM_THREADS=2
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS="${OUT:-$DIR/out}"; mkdir -p "$LOGS" || fail "cannot write $LOGS"; LOGS=$(CDPATH= cd -- "$LOGS" && pwd)
  # a program with an unexpected status stops the script, so an old log is never compared with the paper
  run() { n=$1; f=$2; shift 2; echo "running $n"; "$PY" -E -s -B "$DIR/$f" "$@" > "$LOGS/$n.log" 2>&1; s=$?
          [ "$s" = "$want" ] || { tail -5 "$LOGS/$n.log" >&2; fail "$n ended with status $s"; }; }
  want=0; run spins spins.py; run dimers dimers.py
  want=1; run spins_control spins.py control; run dimers_control dimers.py control
fi
R=$("$PY" -E -s -B "$DIR/check_paper.py" "$LOGS"); s=$?; echo "$R"; [ "$s" = 0 ] || fail "a result does not agree with the paper"
case "$R" in *"RESULT paper ok"*) ;; *) fail "the comparison with the paper did not run" ;; esac
echo "ALL VERIFIED"
