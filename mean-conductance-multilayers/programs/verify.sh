#!/bin/sh
# usage: sh verify.sh PYTHON [OUTFOLDER]     (default: python3 ./out)     last line: RESULT ALL PASSED
# about 3 minutes, one or two threads, below 600 MB. exact.py: standard library only; expansion.py: mpmath; simulate.py, materials.py: numpy, scipy
PY=${1:-python3}; H=$(cd "$(dirname "$0")" && pwd); O=${2:-$H/out}; mkdir -p "$O" || exit 1; O=$(cd "$O" && pwd); cd "$O" || exit 1
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
bad() { echo "RESULT FAILED: $1"; exit 1; }
"$PY" "$H/exact.py" > exact.log 2>&1 && [ "$(tail -1 exact.log)" = "EXACT TESTS PASSED" ] || bad "exact arithmetic"
echo "passed: exact arithmetic"
"$PY" "$H/expansion.py" > expansion.log 2>&1 && [ "$(tail -1 expansion.log)" = "EXPANSION TESTS PASSED" ] || bad "expansion"
echo "passed: expansion for random phases"
"$PY" "$H/simulate.py" > simulate.log 2>&1 && [ "$(tail -1 simulate.log)" = "SIMULATION TESTS PASSED" ] || bad "simulation"
echo "passed: simulations"
"$PY" "$H/materials.py" > materials.log 2>&1 && [ "$(tail -1 materials.log)" = "RESULT materials done" ] || bad "estimates"
echo "done: estimates of Table 1"
# controls: each must be refused, and for the right reason
"$PY" "$H/exact.py" sign > control_sign.log 2>&1 && bad "control sign not refused"; grep -q "^FAILED  A closed forms" control_sign.log || bad "control sign: other reason"
"$PY" "$H/exact.py" box > control_box.log 2>&1 && bad "control box not refused"; grep -q "^FAILED  B Bernstein" control_box.log || bad "control box: other reason"
"$PY" "$H/exact.py" reversal > control_reversal.log 2>&1 && bad "control reversal not refused"; grep -q "^FAILED  C tuned" control_reversal.log || bad "control reversal: other reason"
"$PY" "$H/expansion.py" weight > control_weight.log 2>&1 && bad "control weight not refused"; grep -q "^FAILED  Proposition 4, one layer, M = 2" control_weight.log || bad "control weight: other reason"
echo "refused as they must be: 4 controls"
echo "RESULT ALL PASSED"
