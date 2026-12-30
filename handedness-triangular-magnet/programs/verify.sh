#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      constants (two programs) and all tests: a few minutes, one thread, below 800 MB.
# Needs numpy, scipy and python-flint. The last line must be RESULT ALL PASSED.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
run() { n=$1; f=$2; shift 2; "$PY" -B "$H/$f" "$@" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"; echo "passed: $n"; }
run const1 const1.py; run const2 const2.py; run triangle triangle_test.py; run quantum quantum_test.py; run chessboard chessboard_test.py; run wall wall_test.py
run gluing1 gluing_test.py 1 0 40 11 80; run gluing2 gluing_test.py 2 0.5 40 11 80; run gluing3 gluing_test.py 3 0.8 30 11 80; run gluing4 gluing_test.py 11 0 25 18 40; run gluing5 gluing_test.py 12 0.5 25 18 40
# a control that must fail: at Delta = 1 a triangle without a sign can have arbitrarily small energy
"$PY" -B - > "$O/control.log" 2>&1 <<'X'
import math
z=1e-3; r=math.sqrt(1-z*z); v=[(1,0,0),(-.5,0,math.sqrt(.75)),(-.5,0,-math.sqrt(.75))]
m=[sum(x[k] for x in v) for k in range(3)]; print("energy at Delta = 1 of a triangle whose three products vanish: %.3f"%(.25*sum(t*t for t in m)))
X
grep -q "vanish: 0.000" "$O/control.log" || bad "control"; echo "passed: control"; echo "RESULT ALL PASSED"
