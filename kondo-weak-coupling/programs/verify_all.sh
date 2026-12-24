#!/bin/sh
# usage: sh verify_all.sh [python] [logs]
#   without "logs": runs all programs one after the other (each below 100 MB, a few minutes), then compares the results with the paper
#   with "logs":    only compares the reference logs in logs/ with the paper (seconds)
# The programs test inequalities on small systems. They do not verify the proofs.
# A missing interpreter, a crashed program, a failed test, or a number that differs from the paper ends with FAILED.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
"$PY" -I -B -c 'import sys, numpy, scipy, mpmath; assert sys.version_info >= (3, 9)' || fail "Python 3.9 or later with numpy, scipy and mpmath is needed (requirements.txt)"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS="${OUT:-$DIR/out}"; mkdir -p "$LOGS" || fail "cannot write $LOGS"
  for name in path_weights many_body one_loop low_temperature cloud pair_inequality renormalisation; do
    echo "running $name"
    "$PY" -I -B "$DIR/$name.py" > "$LOGS/$name.log" 2>&1 || { tail -5 "$LOGS/$name.log" >&2; fail "$name"; }
  done
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the check accepted changed numbers"
echo "ALL TESTS PASSED"
