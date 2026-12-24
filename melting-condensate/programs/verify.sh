#!/bin/sh
# usage: sh programs/verify.sh [PYTHON] [quick|full] [OUTPUT_FOLDER]
# quick: the two certificates, the polymer sum, the exact word tests, the controls (about two minutes); full: also the floating-point tests (about five minutes more)
# Needs a C++17 compiler ($CXX, default c++) and Python with numpy. Last line: ALL VERIFIED, or FAILED and exit code 1.
PY=${1:-python3}; STAGE=${2:-quick}; OUT=${3:-verify-out}; CXX=${CXX:-c++}; P=$(cd "$(dirname "$0")" && pwd)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
stop() { echo "FAILED: $*"; exit 1; }
"$PY" -c 'import numpy' 2>/dev/null || stop "numpy is missing"
command -v "$CXX" >/dev/null 2>&1 || stop "no C++ compiler"
mkdir -p "$OUT" && OUT=$(cd "$OUT" && pwd) || stop "output folder"
[ -f "$P/../SHA256SUMS" ] && { (cd "$P/.." && "$PY" -c "
import hashlib
for l in open('SHA256SUMS'):
    h,f=l.split(None,1); assert hashlib.sha256(open(f.strip(),'rb').read()).hexdigest()==h,f
print('ok   checksums')") || stop "checksums"; }
check() { N=$1; W=$2; shift 2; "$@" > "$OUT/$N.log" 2>&1 || { tail -3 "$OUT/$N.log"; stop "$N"; }
  grep -q -- "$W" "$OUT/$N.log" || stop "$N: expected '$W'"; echo "ok   $N: $(grep RESULT "$OUT/$N.log" | tail -1)"; }
for f in energy_2 lattice_sum_2; do "$CXX" -O2 -std=c++17 -o "$OUT/$f" "$P/$f.cpp" || stop "compiling $f.cpp"; done
check energy_1_su3 "RESULT program 1 su3 .* PASS" "$PY" "$P/energy_1.py" su3
check energy_1_u3 "RESULT program 1 u3 .* PASS" "$PY" "$P/energy_1.py" u3
check energy_1_control "RESULT control T=1.1: the bound is negative" "$PY" "$P/energy_1.py" control
check energy_2_su3 "RESULT program 2 su3 .* PASS" "$OUT/energy_2" su3
check energy_2_u3 "RESULT program 2 u3 .* PASS" "$OUT/energy_2" u3
check lattice_sum_1 "RESULT program 1 lattice sums PASS" "$PY" "$P/lattice_sum_1.py"
check lattice_sum_2 "RESULT program 2 lattice sums PASS" "$OUT/lattice_sum_2"
check polymer_sum "RESULT polymer sum PASS" "$PY" "$P/polymer_sum.py"
check words "RESULT words PASS" "$PY" "$P/words.py"
if [ "$STAGE" = full ]; then
  check reduction "RESULT reduction PASS" "$PY" "$P/reduction.py"
  check monotonicity "RESULT monotonicity" "$PY" "$P/monotonicity.py"
  check spin_tests "RESULT spin tests PASS" "$PY" "$P/spin_tests.py"
fi
rm -f "$OUT/energy_2" "$OUT/lattice_sum_2"; echo "ALL VERIFIED ($STAGE)"
