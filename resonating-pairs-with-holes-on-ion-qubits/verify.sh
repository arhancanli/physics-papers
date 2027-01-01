#!/bin/sh
# Runs the tests of the paper, one after the other (about three minutes, below 280 MB). Needs Python 3 with numpy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
OMP_NUM_THREADS=2; OPENBLAS_NUM_THREADS=2; VECLIB_MAXIMUM_THREADS=2; export OMP_NUM_THREADS OPENBLAS_NUM_THREADS VECLIB_MAXIMUM_THREADS
run() { l="logs/$1.log"; shift; "$P" -B "$@" > "$l" 2>&1 || { bad=1; echo "FAILED: $*"; }; cut -c1-400 "$l"; }
run check check.py 300                                # 12 sites: both theorems, every gate, complete runs, controls
run export export.py logs                             # the OpenQASM file read back by a second simulator
for n in 12 24; do cmp "circuit$n.qasm" "logs/circuit$n.qasm" || bad=1; done
run sums sums.py 24                                   # exact sums for the states R and RP
run noise0 noise.py 24 .1 3000 1 0 0 0 24             # 24 sites, every gate: circuit against the formula; signals without errors
run noise1 noise.py 24 .1 6000 1 1.25e-3 7.5e-4 1e-3 24   # the largest errors considered
run shots shots.py 24 .1 3000 1 1500                  # simulated readings of all states, one evaluation
run near near.py states 200 3                         # the two states nearest to passing, the signals T and W2, zeros that must appear
run drift near.py noise 3000 2 1.25e-3 7.5e-4 1e-3 .0205 common   # slow drift that is not removed
run metal metal.py 12                                 # state F on 12 sites (18 sites: "metal.py 18", 360 MB)
run sample evaluate.py sample logs/sample.txt 300 5   # a file of readings ...
run evaluate evaluate.py logs/sample.txt              # ... and its evaluation
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
