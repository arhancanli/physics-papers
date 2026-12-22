#!/bin/sh
# Runs every certificate program once, one after the other, and writes the output to output/. Usage: ./run_all.sh [python]
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bad=0
r(){ o=$1; shift; s=$(date +%s); "$@" > "output/$o.txt" 2>&1; c=$?; echo "$o: exit $c, $(( $(date +%s)-s )) s"; [ $c = 0 ] || bad=1; }
rm -f data/*.jsonl
r table1_A $PY program_a.py 0.5 1.6 22
r table1_B_points $PY program_b_interval.py point 40 $(seq 9 33)
r table1_B $PY program_b_interval.py range 10 32
r contents_A_part $PY contents_a.py 56 0 1
r contents_A $PY contents_a.py 56 merge
r contents_B $PY contents_b.py 40
r contents_C $PY contents_c.py
r weights_1 $PY weights_1.py
r table_size $PY table_size.py
r honeycomb_A $PY honeycomb_a.py
r honeycomb_B $PY honeycomb_b.py 45
r kappa_vortex_AB $PY kappa_vortex_ab.py
r kappa_vortex_C $PY kappa_vortex_c.py
r gap_grid $PY gap_grid.py
r gap_boxes $PY gap_boxes.py
r kappa_delta_1 $PY kappa_delta_1.py
r kappa_delta_2 $PY kappa_delta_2.py
r kappa_delta_3 $PY kappa_delta_3.py
[ $bad = 0 ] && echo "ALL PROGRAMS FINISHED" || echo "SOME PROGRAM FAILED"
exit $bad
