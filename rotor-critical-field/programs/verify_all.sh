#!/bin/sh
# usage: sh verify_all.sh [python] [logs | new]
#   without a second word: runs every program one after the other (15 to 30 minutes, below 600 MB), then compares all results with the paper
#   "logs": only compares the reference logs in logs/ with the paper (seconds)
#   "new":  runs the programs that are new in version 2 (one to three minutes, below 200 MB), takes the reference logs for the others, then compares
# Any missing interpreter, crashed program, failed test, control that does not fail, or number that differs from the paper ends with FAILED and a non-zero status.
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || exit 2
PY="${1:-python3}"
fail() { echo "FAILED: $1" >&2; echo "FAILED"; exit 1; }
command -v "$PY" >/dev/null 2>&1 || fail "no Python interpreter '$PY'"
[ "$("$PY" -c 'print(6*7)' 2>/dev/null)" = 42 ] || fail "'$PY' does not run Python code"
case "${2:-}" in ""|logs|new) ;; *) fail "the second word must be logs or new" ;; esac
"$PY" -c 'import sys, numpy, scipy, mpmath, flint; assert sys.version_info >= (3, 9)' || fail "Python 3.9 or later with numpy, scipy, mpmath and python-flint is needed (requirements.txt)"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 MKL_NUM_THREADS=2
LOGS="$DIR/logs"
if [ "${2:-}" != logs ]; then
  LOGS="${OUT:-$DIR/out}"; mkdir -p "$LOGS" || fail "cannot write $LOGS"
  run() { n=$1; f=$2; shift 2; echo "running $n"; rm -f "$LOGS/$n.log"; "$PY" -I -B "$DIR/$f" "$@" > "$LOGS/$n.tmp" 2>&1; s=$?
          [ $s = "$want" ] || { tail -5 "$LOGS/$n.tmp" >&2; fail "$n ended with status $s"; }; mv "$LOGS/$n.tmp" "$LOGS/$n.log"; }
  if [ "${2:-}" = new ]; then cp "$DIR"/logs/*.log "$LOGS"/ || fail "no reference logs"; fi
  want=0
  run bounds_ball bounds_ball.py; run bounds_int bounds_int.py; run sizes sizes.py; run four_steps tests/four_steps.py; run four_junction tests/four_junction.py
  want=1; run control_bounds_ball bounds_ball.py control; run control_bounds_int bounds_int.py control
  if [ "${2:-}" != new ]; then
  want=0
  run constants_ball constants_ball.py; run constants_walk constants_walk.py; run table_ball table_ball.py; run table_float table_float.py
  for t in one_diagonalisation one_flux two_diagonalisation two_large two_sectors two_flux three_thermal three_thermal_more three_control three_information three_density; do run $t tests/$t.py; done
  run three_insulator_small tests/three_insulator.py small; run three_insulator_t4 tests/three_insulator.py t4
  want=1; run control_ball constants_ball.py control; run control_walk constants_walk.py control
  fi
fi
"$PY" -I -B "$DIR/check_paper.py" "$LOGS" || fail "a result does not agree with the paper"
echo "ALL VERIFIED"
