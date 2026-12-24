#!/bin/sh
# usage: sh programs/verify.sh [python] [logs]
#   without "logs": runs both programs (about half a minute, below 100 MB each) into a new folder and compares the results with each other and with the paper
#   with "logs":    only compares the reference logs in programs/logs with the paper
# A missing interpreter, a failed test, a control that does not fail, or a number that differs ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo FAILED; exit 1; }
"$PY" -c 'import sys, numpy; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy is needed"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS=$(mktemp -d) || fail "no temporary folder"
  for p in program_one program_two; do echo "running $p"; "$PY" -I -B "$DIR/$p.py" > "$LOGS/$p.log" 2>&1 || { tail -5 "$LOGS/$p.log" >&2; fail "$p"; }; done
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the comparison accepted a changed number"
echo "ALL VERIFIED (logs: $LOGS)"
