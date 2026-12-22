#!/bin/sh
# Runs all programs one after the other and writes their output to ./output. About half an hour on a laptop, at most 4 threads and 4 GB.
# usage: sh run_all.sh [python command, e.g. "python3 -I"]      needs Python 3 with numpy, scipy and mpmath, and a C compiler (cc) for cluster24.py
PY=${1:-python3}; cd "$(dirname "$0")" || exit 1; mkdir -p output; bad=0
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 VECLIB_MAXIMUM_THREADS=4 PYTHONDONTWRITEBYTECODE=1
run() { name=$1; shift
  $PY "$@" > "output/$name.log" 2>&1; code=$?
  f=$(grep -c FAIL "output/$name.log"); r=$(grep -c PASS "../logs/$name.log" 2>/dev/null); p=$(grep -c PASS "output/$name.log")
  echo "$name: exit code $code, lines with PASS $p (reference ${r:-none}), with FAIL $f"; [ "$code" = 0 ] && [ "$f" = 0 ] || bad=1; }
run constant_exact constant_exact.py
run clusters clusters.py
run wiring wiring.py
run second_program second_program.py links c wiring toric gadgets cross cell chain fib
run printed_numbers printed_numbers.py
run cluster24_small cluster24.py small
run gadgets_series gadgets_series.py
run gadgets_diagonalisation gadgets_diagonalisation.py
run fibonacci fibonacci.py
run fibonacci_second fibonacci_second.py
run honeycomb_words honeycomb_words.py
run honeycomb_fluxes honeycomb_fluxes.py
run honeycomb_fluxes_second honeycomb_fluxes_second.py
run honeycomb_walks honeycomb_walks.py
run honeycomb_torus honeycomb_torus.py
run cluster24_big cluster24.py big
[ $bad = 0 ] && echo "ALL PROGRAMS FINISHED WITHOUT A FAILURE" || echo "AT LEAST ONE FAILURE"
exit $bad
