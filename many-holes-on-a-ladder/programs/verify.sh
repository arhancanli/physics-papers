#!/bin/bash
# Runs every check of the paper, one program at a time. Needs Python 3.10 or later with numpy, scipy and python-flint; below 300 MB.
# usage: PYTHON=python3 bash verify.sh [LOGDIR]        about 6 minutes on a laptop (two threads)
cd "$(dirname "$0")" || exit 1; PY=${PYTHON:-python3}; L=${1:-$(mktemp -d)}; mkdir -p "$L"; export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2; SECONDS=0
r() { o=$1; shift; "$PY" -B "$@" > "$L/$o.log" 2>&1; }
for f in certs/*.npz; do n=$(basename "$f" .npz); r checkc_$n checkc.py "$f"; r checka_$n checka.py . "$f"; r checkb_$n checkb.py "$f"; done
for d in eps kappa ehat X Y; do r control_C_$d checkc.py certs/P4_pairs.npz $d; r control_A_$d checka.py . certs/P4_pairs.npz $d; done
for f in states/*.npz; do n=$(basename "$f" .npz); r upperc_$n upperc.py "$f"; r uppera_$n uppera.py . "$f"; r upperb_$n upperb.py "$f"; done
r control_upperC upperc.py states/mpsP_64_4.npz --wrong
r ring4 ringtest.py . 4 3 2 20000; r ring6 ringtest.py . 6 3 2 20000
"$PY" -B table.py "$L"; s=$?; echo "time $SECONDS s, logs in $L"; exit $s
