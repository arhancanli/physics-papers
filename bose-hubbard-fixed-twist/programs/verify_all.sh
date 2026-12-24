#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [logs]
#   without "logs": runs every program, one after the other (about a minute, one thread, below 100 MB), then compares the results with the paper
#   with "logs":    only compares the reference logs in logs/ with the paper (a second)
# Exit status 0 and the last line ALL VERIFIED only if every program, every control and every comparison gave its expected result.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
[ "$("$PY" -I -B -c 'print(6*7)' 2>/dev/null)" = 42 ] || fail "'$PY' does not run Python code"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  "$PY" -I -B -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy and scipy is needed (requirements.txt)"
  LOGS="${OUT:-}"
  if [ -z "$LOGS" ]; then LOGS=$(mktemp -d "${TMPDIR:-/tmp}/bhtwist.XXXXXX") || fail "no temporary folder"; else mkdir -p "$LOGS" || fail "cannot write $LOGS"; fi
  run() { n="$1"; want="$2"; shift 2
    "$PY" -I -B "$DIR/$@" > "$LOGS/$n.log" 2>&1 || { tail -5 "$LOGS/$n.log" >&2; fail "$n"; }
    [ "$(tail -1 "$LOGS/$n.log")" = "$want" ] || { tail -5 "$LOGS/$n.log" >&2; fail "$n"; }
    echo "$n: $want"; }
  P="RESULT PASS"; C="RESULT CONTROLS REFUTED"
  for n in inputs counter_1 counter_2 comparison_1 comparison_2 fields_1 fields_2 box_1 box_2 integral_1 integral_2 lemmas; do run $n "$P" $n.py; done
  for n in inputs counter_1 box_1 box_2 integral_1 lemmas; do run ${n}_control "$C" $n.py control; done
  run controls "$C" controls.py
  echo "logs: $LOGS"
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control || fail "the comparison accepted a changed number"
echo "ALL VERIFIED"
