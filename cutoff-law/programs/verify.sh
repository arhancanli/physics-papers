#!/bin/sh
# usage: sh programs/verify.sh [python] [logs]
#   without "logs": compiles both solvers, runs all programs (five to ten minutes, below 300 MB) in a new folder and compares the results with each other and with the paper
#   with "logs":    only compares the reference logs in programs/logs with the paper
# A missing tool, a failed run, a number that differs, or a control that does not fail ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo FAILED; exit 1; }
"$PY" -c 'import sys; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later is needed"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  "$PY" -c 'import numpy, scipy, mpmath' 2>/dev/null || fail "numpy, scipy and mpmath are needed"
  LOGS=$(mktemp -d) || fail "no temporary folder"
  for k in one two; do
    "${CC:-cc}" -O3 -ffast-math -o "$LOGS/solver_$k" "$DIR/solver_$k.c" -lm || fail "compilation of solver_$k.c"
    echo "running program_$k"; "$PY" -I -B "$DIR/program_$k.py" "$LOGS/solver_$k" "$LOGS" > "$LOGS/program_$k.log" 2>&1 || { tail -5 "$LOGS/program_$k.log" >&2; fail "program_$k"; }
  done
  echo "running grid"; "$PY" -I -B "$DIR/grid.py" > "$LOGS/grid.log" 2>&1 || { tail -5 "$LOGS/grid.log" >&2; fail grid; }
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the comparison accepted a changed number"
echo "ALL VERIFIED (logs: $LOGS)"
