#!/bin/sh
# usage: tests.sh PYTHON DIR   (called by run_all.sh; needs BINDIR; DIR = cell lists). Floating-point tests and controls that must fail. The proofs do not use them.
PY=${1:-python3}; D=$2; H=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); A="-0.0006 -0.0022 0.0028 0.23"
# go COMMAND...: a program that refuses because the computer is busy (or a stop file exists) is started again after 20 seconds
go() { k=0; while :; do "$@" > $T/out 2>&1; if grep -q '^REFUSED' $T/out && [ $k -lt 500 ]; then k=$((k+1)); sleep 20; else break; fi; done; cat $T/out; }
go "$PY" -I -B "$H/floquet.py" -0.0006 -0.0022 0.0028 0.23 -0.23 0 0.0028 12 $T/fl | sed 's/^/example trap: /'
for n in 6 10; do export DUMPJ=$T/J$n; go "$BINDIR/nf" $T/fl $n 9 | grep "defect deg"; done
echo "== 1. J of degree 10 against the third program (other principle)"
export DUMP=$T/M; go "$BINDIR/period_map" 0.23 0.052930056710775047 0.015122873345935728 10 | grep "beta\|consistency\|60 exact\|T =" ; go "$PY" -I -B "$H/compare_j.py" $T/J10 $T/M
echo "== 2. J along true motions"
for r in 0.02 0.05; do go "$PY" -I -B "$H/test_orbit.py" $T/fl $T/J10 $A $r 3000; done; echo "control: largest coefficient of degree 4 changed by 1 per cent"; go "$PY" -I -B "$H/test_orbit.py" $T/fl $T/J10 $A 0.05 1000 bad | tail -1
echo "== 3. |dJ/dt| with the exact force at random points against the proved bound"
go "$PY" -I -B "$H/floquet_iv.py" $T/pt 5 0.0028 0 -0.0006 0 -0.0022 0 0.23 0 0 > /dev/null; for n in 6 10; do go "$PY" -I -B "$H/test_rate.py" $T/fl $T/J$n $A $n $T/pt; done
echo "== 4. twist matrix"
go "$PY" -I -B "$H/floquet.py" -0.6e-7 -2.2e-7 2.8e-7 0.0023 -0.0023 0 2.8e-7 6 $T/small > /dev/null; go "$PY" -I -B "$H/twist_check.py" $T/small $T/fl
echo "== 5. displacements"
go "$PY" -I -B "$H/check_starts.py" "$D"
echo "== 6. controls that must fail"
go "$PY" -I -B "$H/floquet_iv.py" $T/res 5 0.0169 1e-2 -0.0074 1e-4 -0.0095 1e-4 0.45 1e-2 1e-4 > /dev/null; echo "resonance 6 beta_x + beta_z = 2: $(go "$BINDIR/nfball" $T/res 8 5 1e-6 | tail -1)"
echo "resonance beta_y = beta_z: $(go "$PY" -I -B "$H/twist_region.py" A $T/tw 0.1 0.102 1 0.09 0.1 1 0.04 0 1)"
rm -r $T; echo "RESULT tests done"
