#!/bin/sh
# usage: sh programs/verify.sh [PYTHON] [quick|full] [OUTPUT_FOLDER]
# quick: the two certificates for the lattice integral, the tests in exact arithmetic, the algebra of the flow, the controls (about ten seconds)
# full: also the floating-point tests (about one minute). Less than 100 MB of memory. Last line: ALL VERIFIED, or FAILED and exit code 1.
PY=${1:-python3}; STAGE=${2:-quick}; OUT=${3:-verify-out}; P=$(cd "$(dirname "$0")" && pwd)
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
stop() { echo "FAILED: $*"; exit 1; }
"$PY" -c 'import numpy, scipy, flint' 2>/dev/null || stop "numpy, scipy or python-flint is missing"
mkdir -p "$OUT" && OUT=$(cd "$OUT" && pwd) || stop "output folder"
[ -f "$P/../SHA256SUMS" ] && { (cd "$P/.." && "$PY" -c "
import hashlib
for l in open('SHA256SUMS'):
    h,f=l.split(None,1); assert hashlib.sha256(open(f.strip(),'rb').read()).hexdigest()==h,f
print('ok   checksums')") || stop "checksums"; }
check() { N=$1; W=$2; shift 2; "$PY" "$P/$1" ${2:+"$2"} ${3:+"$3"} > "$OUT/$N.log" 2>&1 || { tail -3 "$OUT/$N.log"; stop "$N"; }
  grep -q -- "$W" "$OUT/$N.log" || stop "$N: expected '$W'"; echo "ok   $N: $(grep RESULT "$OUT/$N.log" | tail -1 | cut -c1-150)"; }
check lattice_integral_1 "RESULT program 1 W < .* PASS" lattice_integral_1.py
check lattice_integral_2 "RESULT program 2 W < .* PASS" lattice_integral_2.py
check interpolation "RESULT interpolation PASS" interpolation.py
check flow_algebra "RESULT flow algebra PASS" flow_algebra.py
check flow_algebra_control "fails without the inverse: True" flow_algebra.py control
check torus_2 "RESULT torus 2 PASS" torus_2.py
check controls "RESULT controls PASS" controls.py
if [ "$STAGE" = full ]; then
  check torus_1_2x4 "RESULT torus 1 PASS" torus_1.py 2 4
  check torus_1_4x2 "RESULT torus 1 PASS" torus_1.py 4 2
  check torus_3 "RESULT torus 3 PASS" torus_3.py
  check second_order "RESULT second order PASS" second_order.py 16
  check free_propagator "RESULT free propagator PASS" free_propagator.py
fi
echo "ALL VERIFIED ($STAGE)"
