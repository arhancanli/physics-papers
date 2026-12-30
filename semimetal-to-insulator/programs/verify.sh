#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      constants of the paper and all tests: a few minutes, one thread, about 300 MB.
# Needs numpy, scipy and python-flint. The last line must be RESULT ALL PASSED.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
for n in constants spectra curves response; do "$PY" -B "$H/$n.py" > "$O/$n.log" 2>&1 || bad "$n"; tail -1 "$O/$n.log" | grep -q "^RESULT ok" || bad "$n"; echo "passed: $n"; done
# controls inside the programs: cases outside the theorems must fall below the bounds
[ "$(grep -c 'BELOW the two-electron gap' "$O/spectra.log")" = 5 ] || bad "controls of spectra"; [ "$(grep -c 'doped (control)' "$O/curves.log")" = 2 ] || bad "controls of curves"; echo "passed: controls"
echo "RESULT ALL PASSED"
