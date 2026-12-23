#!/bin/sh
# Usage: sh programs/verify_all.sh PYTHON [paper]
#   with "paper": only compares the reference logs with the paper (seconds)
#   without:      runs every program into a new folder and compares the new logs with the paper (about fifteen minutes, below 700 MB)
# Any missing program, failed assertion or wrong number ends the script with a non-zero status.
set -eu
PY="${1:-python3}"
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
command -v "$PY" >/dev/null 2>&1 || { echo "FAILED: no Python interpreter '$PY'" >&2; exit 2; }
"$PY" -c 'import sys, numpy, scipy, flint; assert sys.version_info >= (3, 9)' || { echo "FAILED: Python 3.9+ with numpy, scipy, python-flint is needed" >&2; exit 2; }
[ "$("$PY" -c 'print(6*7)')" = 42 ] || { echo "FAILED: '$PY' is not a Python interpreter" >&2; exit 2; }
if [ "${2:-}" = paper ]; then "$PY" -I -B "$DIR/check_paper.py"; exit $?; fi
OUT=$(mktemp -d)
for p in constants_1 constants_2 zero_temperature_1 zero_temperature_2 constant_d2_better section10_second temperature_1 temperature_2 temperature_3 simpler_form_1 simpler_form_2 tests_energy tests_constant tests_pointer tests_spin tests_lemma tests_winding tests_finite; do
  ARGS=; TS=".1 .2 .3 .5 .7 1 1.2 1.3 1.4 1.45 1.5 1.55 1.6 1.61"; if [ $p = temperature_1 ]; then ARGS="S 48 $TS"; elif [ $p = temperature_2 ]; then ARGS="$TS"; fi
  echo "running $p"
  "$PY" -I -B "$DIR/$p.py" $ARGS > "$OUT/$p.log" 2> "$OUT/$p.err" || { echo "FAILED: $p" >&2; tail -5 "$OUT/$p.err" >&2; exit 1; }
  grep -q '^RESULT' "$OUT/$p.log" || { echo "FAILED: $p has no RESULT line" >&2; exit 1; }
done
"$PY" -I -B "$DIR/check_paper.py" "$OUT" || { echo "FAILED: numbers differ from the paper" >&2; exit 1; }
echo "ALL PASSED (logs in $OUT)"
