#!/bin/sh
# Runs the test programs of the paper, one after the other (a few minutes, below 280 MB each). Needs Python 3 with numpy, scipy and mpmath, and the C compiler cc for the last one. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
OMP_NUM_THREADS=2; OPENBLAS_NUM_THREADS=2; VECLIB_MAXIMUM_THREADS=2; export OMP_NUM_THREADS OPENBLAS_NUM_THREADS VECLIB_MAXIMUM_THREADS
run() { l="logs/$1.log"; shift; "$P" -B "$@" > "$l" 2>&1 || { bad=1; echo "FAILED: $*"; }; echo "== $*"; cat "$l"; }
run ed_check ed_check.py
run measure_check measure_check.py
run packet_check packet_check.py
run hosts_lemma hosts_check.py lemma
run hosts_nrg hosts_check.py nrg
run mc_check mc_check.py
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
