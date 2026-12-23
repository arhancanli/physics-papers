#!/bin/sh
# Usage: sh programs/verify_all.sh PYTHON [paper]
#   with "paper": only compares the reference logs with the paper (seconds)
#   without:      runs every program into a new folder and compares the new logs with the paper (about twenty minutes, below 700 MB)
# Needs Python and a C compiler (cc, or the one named in the variable CC). Any missing program, failed assertion or wrong number ends the script with a non-zero status.
set -eu
PY="${1:-python3}"
DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
command -v "$PY" >/dev/null 2>&1 || { echo "FAILED: no Python interpreter '$PY'" >&2; exit 2; }
"$PY" -c 'import sys, numpy, scipy, flint; assert sys.version_info >= (3, 9)' || { echo "FAILED: Python 3.9+ with numpy, scipy, python-flint is needed" >&2; exit 2; }
[ "$("$PY" -c 'print(6*7)')" = 42 ] || { echo "FAILED: '$PY' is not a Python interpreter" >&2; exit 2; }
if [ "${2:-}" = paper ]; then "$PY" -I -B "$DIR/check_paper.py"; exit $?; fi
CC="${CC:-cc}"
command -v "$CC" >/dev/null 2>&1 || { echo "FAILED: no C compiler '$CC'" >&2; exit 2; }
OUT=$(mktemp -d)
for p in constants_1 constants_2 zero_temperature_1 zero_temperature_2 constant_d2_better section10_second temperature_1 temperature_2 temperature_3 simpler_form_1 simpler_form_2 tests_energy tests_constant tests_pointer tests_spin tests_lemma tests_winding tests_finite every_size_1; do
  ARGS=; TS=".1 .2 .3 .5 .7 1 1.2 1.3 1.4 1.45 1.5 1.55 1.6 1.61"; if [ $p = temperature_1 ]; then ARGS="S 48 $TS"; elif [ $p = temperature_2 ]; then ARGS="$TS"; fi
  echo "running $p"
  "$PY" -I -B "$DIR/$p.py" $ARGS > "$OUT/$p.log" 2> "$OUT/$p.err" || { echo "FAILED: $p" >&2; tail -5 "$OUT/$p.err" >&2; exit 1; }
  grep -q '^RESULT' "$OUT/$p.log" || { echo "FAILED: $p has no RESULT line" >&2; exit 1; }
done
echo "running every_size_2"
"$CC" -O2 -frounding-math -ffp-contract=off -o "$OUT/every_size_2" "$DIR/every_size_2.c" -lm || { echo "FAILED: every_size_2.c does not compile" >&2; exit 1; }
for a in "selftest" "g1 2 2 198 48 0.018 2.2" "g1 3 2 58 48 0.1 4" "g2 2 200 3998 48 0.018 2.2" "g2 3 60 598 48 0.1 4" "g3 2 4000 40000 0.018 2.2" "g3 3 600 1000 0.1 4"; do
  "$OUT/every_size_2" $a >> "$OUT/every_size_2.log" || { echo "FAILED: every_size_2 $a" >&2; exit 1; }
done
echo "controls, must be refused:" >> "$OUT/every_size_2.log"
for a in "g3 2 4000 40000 0.021 2.2" "g3 3 600 1000 0.12 4"; do
  if "$OUT/every_size_2" $a >> "$OUT/every_size_2.log"; then echo "FAILED: every_size_2 accepts the control $a" >&2; exit 1; fi
done
"$PY" -I -B "$DIR/check_paper.py" "$OUT" || { echo "FAILED: numbers differ from the paper" >&2; exit 1; }
echo "ALL PASSED (logs in $OUT)"
