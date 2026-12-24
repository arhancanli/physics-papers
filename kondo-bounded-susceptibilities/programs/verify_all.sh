#!/bin/sh
# usage: sh verify_all.sh [python] [logs]
#   without "logs": runs all programs one after the other (each below 100 MB, about two minutes), then compares the results with the paper
#   with "logs":    only compares the reference logs in logs/ with the paper (seconds)
# A missing interpreter, a crashed program, a failed test, a control that does not fail, or a number that differs from the paper ends with FAILED.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
"$PY" -I -B -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' || fail "Python 3.9 or later with numpy and scipy is needed (requirements.txt)"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS="${OUT:-$DIR/out}"; mkdir -p "$LOGS" || fail "cannot write $LOGS"
  run() { name=$1; prog=$2; shift 2; echo "running $name"; "$PY" -I -B "$DIR/$prog" "$@" > "$LOGS/$name.log" 2>&1 || { tail -5 "$LOGS/$name.log" >&2; fail "$name"; }; }
  run small_systems small_systems.py
  run second_lemmas second_tests.py lemmas
  run second_variation second_tests.py variation
  run slow_fields_one slow_fields_one.py
  run slow_fields_two slow_fields_two.py
  run rings_4_6_8 rings.py 4 6 8
  run rings_10 rings.py 10
  run renormalisation renormalisation.py
  run thermal_chain thermal_chain.py
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the check accepted changed numbers"
echo "ALL VERIFIED"
