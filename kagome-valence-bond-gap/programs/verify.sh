#!/bin/sh
# usage: sh programs/verify.sh [python] [logs]
#   without "logs": compiles the two counting programs, runs all programs (a few minutes, below 400 MB) into a new folder and compares the results with the paper
#   with "logs":    only compares the reference logs in programs/logs with the paper
# A missing interpreter or compiler, a failed test, a control that does not fail, or a number that differs ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo FAILED; exit 1; }
"$PY" -c 'import sys, numpy, scipy, mpmath; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy, scipy and mpmath is needed"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 MKL_NUM_THREADS=2
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS=$(mktemp -d) || fail "no temporary folder"
  CXX="${CXX:-c++}"
  for p in one two; do "$CXX" -O3 -o "$LOGS/count_$p.bin" "$DIR/count_$p.cpp" || fail "compiler"; done
  echo "running the counts"; "$LOGS/count_one.bin" 31 > "$LOGS/count_one.log" || fail count_one; "$LOGS/count_two.bin" 30 34 > "$LOGS/count_two.log" || fail count_two
  run() { n="$1"; shift; echo "running $n"; "$PY" -I -B "$@" > "$LOGS/$n.log" 2>&1 || { tail -5 "$LOGS/$n.log" >&2; fail "$n"; }; }
  run conditions_exact "$DIR/conditions_exact.py" "$LOGS/count_one.log" "$LOGS/count_two.log"
  run conditions_interval "$DIR/conditions_interval.py" "$LOGS/count_two.log"
  for p in small_overlap_exact kagome_pattern correlation_tests cylinder_correlations lemma_tests column_test; do run $p "$DIR/$p.py"; done
  run small_overlap_numeric_near "$DIR/small_overlap_numeric.py" near 1/16,1/2
  run small_overlap_numeric_leg "$DIR/small_overlap_numeric.py" leg 1/16,1/2
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the comparison accepted a changed number"
echo "ALL VERIFIED (logs: $LOGS)"
