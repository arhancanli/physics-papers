#!/bin/bash
# Runs all programs, checks their RESULT lines, and runs three controls that MUST fail.  This does not verify the proofs in the paper.
# usage: ./verify.sh [python] [OUTFOLDER] ; needs requirements.txt and a C compiler; about five minutes, one thread, below 300 MB.   (RUN="nice -n 10" possible)
PY=${1:-python3}; OUT=${2:-$(mktemp -d)}; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd); cd "$(dirname "$0")" || exit 1; bad=0
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
run() { $RUN "$PY" "$1.py" > "$OUT/$1.log" 2>&1; c=$?; if [ $c = 0 ] && grep -q "^RESULT $1: $2" "$OUT/$1.log" && ! grep -q "Traceback\|FAILED\|NOT PROVED" "$OUT/$1.log"; then grep "^RESULT" "$OUT/$1.log"; else echo "FAILED: $1"; bad=1; fi; }
control() { $RUN "$PY" "$1.py" --control > "$OUT/$1_control.log" 2>&1; c=$?; if [ $c = 1 ] && grep -q "^CONTROL not provable, as it must be" "$OUT/$1_control.log"; then echo "control $1 fails, as it must"; else echo "FAILED: control $1"; bad=1; fi; }
echo "-- parts of the proofs, rigorous rounding"; run kappa_cells PROVED; run strong_ball "ALL ROWS PROVED"
echo "-- controls"; control kappa_cells; control strong_ball; control weak_table
echo "-- table for weak coupling, double precision with error terms"; run weak_table PASSED
echo "-- second programs and tests, ordinary floating point"
if cc -O2 -o "$OUT/kappa_polygon" kappa_polygon.c -lm && $RUN "$OUT/kappa_polygon" > "$OUT/kappa_polygon.log" && grep -q "^RESULT kappa_polygon: PASSED" "$OUT/kappa_polygon.log"; then cat "$OUT/kappa_polygon.log"; else echo "FAILED: kappa_polygon"; bad=1; fi
run kappa_value ended; run strong_check PASSED; run weak_check PASSED; run test_exact PASSED
if [ $bad = 0 ]; then echo "RESULT verify: all programs passed and the three controls failed as they must"; else echo "RESULT verify: FAILED"; exit 1; fi
