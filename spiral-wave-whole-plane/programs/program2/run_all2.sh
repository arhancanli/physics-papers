#!/bin/sh
# second program, complete chain; usage: sh run_all2.sh PYTHON SP1.npz OUTDIR   (SP1: difference solution, only a starting value for the floating-point part). At most 0.7 GB a process.
export OPENBLAS_NUM_THREADS=${T:-3} VECLIB_MAXIMUM_THREADS=${T:-3} OMP_NUM_THREADS=${T:-3}
PY=$1; S=$3; C=$(cd "$(dirname "$0")" && pwd); mkdir -p "$S"; P="$PY -u -B"; OM=1.3660379085573; export PYTHONPATH="$C"
$P $C/s2_series.py $OM 0 $S/phase.npz - 18 $2 > $S/start.log 2>&1
$P $C/s2_series.py $OM 5e-10 $S/ser.npz $S/phase.npz 18 - 5 > $S/series.log 2>&1
$P $C/s6_tail.py $S/ser.npz $S/tail.npz 40 > $S/tail.log 2>&1 &
$P $C/s3_solve.py $S/ser.npz $2 $S/sol.npz 112 14 > $S/solve.log 2>&1
$P $C/s4_residual.py $S/ser.npz $S/sol.npz $S/res.npz > $S/residual.log 2>&1
$P $C/s5_core.py $S/ser.npz $S/sol.npz $S/core.npz 40 50 100 120 .12 .18 24 7 14 5 13 > $S/core.log 2>&1
wait
$P $C/s7_assembly.py $S/ser.npz $S/res.npz $S/core.npz $S/tail.npz $S/sol.npz > $S/assembly.log 2>&1
$P $C/selftest.py $S/ser.npz > $S/selftest.log 2>&1
# controls, each must FAIL (noe: without the row of the phase flux there are fewer equations than unknowns, it has to fail by counting; dir: that row in a direction which does not see the critical force of the last cell)
$P $C/s4_residual.py $S/ser.npz $S/sol.npz $S/resA.npz eps > $S/control_eps.log 2>&1; $P $C/s7_assembly.py $S/ser.npz $S/resA.npz $S/core.npz $S/tail.npz $S/sol.npz > $S/control_eps_assembly.log 2>&1
$P $C/s5_core.py $S/ser.npz $S/sol.npz $S/coreA.npz 40 50 100 120 .06 .09 24 7 14 5 13 > $S/control_smallq.log 2>&1
$P $C/s5_core.py $S/ser.npz $S/sol.npz $S/coreB.npz 40 50 100 120 .12 .18 24 7 14 5 13 noe > $S/control_noe.log 2>&1
$P $C/s5_core.py $S/ser.npz $S/sol.npz $S/coreC.npz 40 50 100 120 .12 .18 24 7 14 5 13 dir > $S/control_dir.log 2>&1
$P $C/s6_tail.py $S/ser.npz $S/tailA.npz 40 omega > $S/control_tail.log 2>&1
grep -h RESULT $S/*.log | cut -c1-230; tail -1 $S/assembly.log | cut -c1-230
