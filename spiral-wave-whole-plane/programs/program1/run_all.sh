#!/bin/sh
# complete chain; usage: sh run_all.sh PYTHON START.npz OUTDIR  (START = sp1.npz: difference solution, only a starting value). About 10 minutes, below 0.4 GB a process.
export OPENBLAS_NUM_THREADS=3 VECLIB_MAXIMUM_THREADS=3
PY=$1; S=$3; C=$(cd "$(dirname "$0")" && pwd); mkdir -p "$S"; cp "$2" "$S/start.npz" && mv "$S/start.npz" "$S/sp1.npz"; P="nice -n 10 $PY -X faulthandler -u -I -B"
$P $C/newton_fe.py $S 60 112 13 18 16 20 $S/ub 2e-10 > $S/newton.log 2>&1
for x in p m c; do $P $C/series_cert.py $S/ub$x.npz 0 200 20 1.05 $S/ser$x.pkl 0 $S/ubc.npz > $S/series_$x.log 2>&1 & done; wait
$P $C/series_cert.py $S/ubc.npz 1e-6 120 20 1.05 $S/serD.pkl 0 $S/ubc.npz > $S/series_D.log 2>&1
$P $C/newton_fe.py $S 60 112 13 18 2 20 $S/ub 2e-10 $S/ser > $S/polish.log 2>&1
for x in p m c; do $P $C/res_cert.py $S/ub${x}x.npz $S/ser$x.pkl $S/res$x.pkl > $S/residual_$x.log 2>&1 & done; wait
$P $C/tail_cert.py $S/ubc.npz 40 100 60 0.04 > $S/tail_cert.log 2>&1
$P $C/core_cert.py $S/ubc.npz 100 120 40 8 0.12 0.18 14 10 300 24 13 > $S/core_cert.log 2>&1
$P $C/assemble.py $S $S/serD.pkl > $S/assemble.log 2>&1
tail -1 $S/assemble.log
