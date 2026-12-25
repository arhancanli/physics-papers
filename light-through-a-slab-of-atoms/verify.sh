#!/bin/sh
# Runs all programs, writes logs/, compares the main numbers with the paper. PY selects the interpreter. One thread, below 100 MB, about two minutes.
cd "$(dirname "$0")/programs" || exit 1
PY=${PY:-python3}; mkdir -p ../logs
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
run() { log=../logs/$1.log; shift; "$PY" -B "$@" > "$log" 2>&1; echo "$*: $(tail -n 1 "$log")"; }
run a_constants  a_constants.py
run d_constants  d_constants.py
run a_lattice    a_lattice.py
run a_static     a_static.py
run a_slab       a_slab.py
run a_bounds     a_bounds.py
run a_index      a_index.py
run a_example    a_example.py
run a_time       a_time.py 20 200 150
run a_time_front a_time.py 40 2 90 kink
run b_const      b_checks.py const
run b_lemma      b_checks.py lemma
run b_slab       b_checks.py slab
run b_example    b_checks.py example
run c_layers     c_layers.py
run c_bounds     c_bounds.py
run c_pulse      c_pulse.py
run c_numbers    c_numbers.py
run e_packet     e_packet.py
run controls     controls.py
run figures      figures.py
"$PY" -B summary.py ../logs; s=$?
"$PY" -B summary.py ../logs control || s=1   # one number is changed in memory: the comparison must fail
[ "$s" = 0 ] && echo "VERIFY OK" || echo "VERIFY NOT OK"
exit "$s"
