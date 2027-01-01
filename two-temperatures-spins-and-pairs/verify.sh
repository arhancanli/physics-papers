#!/bin/sh
# Runs all programs of the paper, one after the other (a few minutes, below 280 MB). Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
OMP_NUM_THREADS=2; OPENBLAS_NUM_THREADS=2; VECLIB_MAXIMUM_THREADS=2; export OMP_NUM_THREADS OPENBLAS_NUM_THREADS VECLIB_MAXIMUM_THREADS
for n in order_half_filling order_enclosed electrons_two_bonds holes_in_a_field cube_all_fields flux_sum_and_inputs constants; do
  "$P" -B "$n.py" > "logs/$n.log" 2>&1 || { bad=1; echo "FAILED: $n"; }; echo "== $n"; cat "logs/$n.log"
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
