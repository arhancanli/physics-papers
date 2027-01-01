#!/bin/sh
# Runs the checks of the paper, one after the other (about four minutes, below 280 MB). Needs Python 3 with numpy (2.0 or later) and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
OMP_NUM_THREADS=2; OPENBLAS_NUM_THREADS=2; VECLIB_MAXIMUM_THREADS=2; export OMP_NUM_THREADS OPENBLAS_NUM_THREADS VECLIB_MAXIMUM_THREADS
run() { n="$1"; shift; "$P" -B "$@" > "logs/$n.log" 2>&1 || { bad=1; echo "FAILED: $n"; }; cat "logs/$n.log"; }
run tile tile.py
run ranks ranks.py
run signs signs.py
run flux flux.py
run ground12 ground.py 2 2 flux 2,3,4,5,6,7,8,9,10,11,12 5 60
run ground18a ground.py 2 3 flux 2,3,4,5,6 3 60
run ground18b ground.py 2 3 flux 16 2 40
run ground18c ground.py 2 3 flux 17 3 60
run ground18d ground.py 2 3 flux 18 8 80
run ground18noflux ground.py 2 3 uniform 18 8 80
run order12 order.py 2 2 6
run order18 order.py 2 3 4
run cylinder cylinder.py test
run cylcheck cylcheck.py
run holes holes.py
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
