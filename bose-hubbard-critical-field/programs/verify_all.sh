#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [logs]
#   without "logs": runs all nine programs one after the other (about a minute, one thread, below 100 MB), then compares the results with the paper
#   with "logs":    only compares the reference logs in logs/ with the paper (a second)
# New logs go to a new temporary folder, or to $OUT. A missing interpreter, a crashed program, a failed test, a control that does not fail, or a
# number that differs from the paper ends with FAILED and a non-zero status. The last line ALL VERIFIED appears only if everything gave its expected result.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
[ "$("$PY" -I -B -c 'print(6*7)' 2>/dev/null)" = 42 ] || fail "'$PY' does not run Python code"
case "${2:-}" in ''|logs) ;; *) fail "unknown argument '$2'";; esac
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
LOGS="$DIR/logs"; MODE=reference
if [ "${2:-}" != logs ]; then
  "$PY" -I -B -c 'import sys, numpy, scipy; assert sys.version_info >= (3, 9)' 2>/dev/null || fail "Python 3.9 or later with numpy and scipy is needed (requirements.txt)"
  MODE=new; LOGS="${OUT:-}"
  if [ -z "$LOGS" ]; then LOGS=$(mktemp -d "${TMPDIR:-/tmp}/bhfield.XXXXXX") || fail "no temporary folder"; else mkdir -p "$LOGS" || fail "cannot write $LOGS"; fi
  for t in one_crowding one_measurement one_copies one_range two_crowding two_measurement two_comparison two_copies two_range; do
    "$PY" -I -B "$DIR/$t.py" > "$LOGS/$t.log" 2>&1 || { tail -5 "$LOGS/$t.log" >&2; fail "$t"; }
    echo "$t: $(tail -1 "$LOGS/$t.log")"
  done
  echo "logs: $LOGS"
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" $MODE || fail "a result does not agree with the paper"
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" control >/dev/null 2>&1 && fail "the comparison accepted a changed number"
echo "ALL VERIFIED"
