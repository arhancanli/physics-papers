#!/bin/sh
# usage: sh programs/verify.sh [python] [logs]
#   without "logs": runs all programs (about half a minute, up to 400 MB) into a new folder and compares the results with the paper
#   with "logs":    only compares the reference logs in programs/logs with the paper
# This checks the finite computations. It does not verify the proofs.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo FAILED; exit 1; }
"$PY" -I -c 'import sys, numpy, mpmath; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy and mpmath is needed"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 MKL_NUM_THREADS=2
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS=$(mktemp -d) || fail "no temporary folder"
  for p in net_a net_b angles_a angles_b rings_a rings_b small_tests; do echo "running $p"; "$PY" -I -B "$DIR/$p.py" > "$LOGS/$p.log" 2>&1 || { tail -5 "$LOGS/$p.log" >&2; fail "$p"; }; done
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the comparison accepted a changed number"
echo "ALL NUMBERS AGREE (logs: $LOGS)"
