#!/bin/sh
# Runs all programs and writes logs/. PY selects the interpreter (needs numpy and python-flint). A few minutes, one thread, below 100 MB.
cd "$(dirname "$0")/programs" || exit 1
PY=${PY:-python3}; mkdir -p ../logs
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
run() { log=../logs/$1.log; shift; "$PY" -B "$@" > "$log" 2>&1; tail -n 1 "$log"; }
run a_left      a_grid.py left
run a_right_1   a_grid.py right 2.1 8
run a_right_2   a_grid.py right 8 24
run a_right_3   a_grid.py right 24 33
run a_right_4   a_grid.py right 33 36
run a_right_5   a_grid.py right 36 38
run a_right_6   a_grid.py right 38 39.05
run a_middle    a_middle.py 1.92 2.11 760
run a_large     a_large.py 11 20
run b_left      b_grid.py left
run b_right_1   b_grid.py right 1.99722 14
run b_right_2   b_grid.py right 14 24
run b_right_3   b_grid.py right 24 31
run b_right_4   b_grid.py right 31 35.5
run b_right_5   b_grid.py right 35.5 39.05
run b_middle    b_grid.py mid 1.97 2.025 27500
run b_point     b_grid.py point 1.9972
run b_large     b_large.py 11
run controls    controls.py
run curve       curve.py
"$PY" -B summary.py ../logs
