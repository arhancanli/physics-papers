#!/bin/bash
# verify.sh PYTHON OUTFOLDER : runs both programs (numpy and scipy needed), a few minutes, below 280 MB. Last line: RESULT ALL PASSED
set -u; PY=${1:?python}; O=${2:?folder for the output}; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$O"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"$PY" -B "$D/harmonic_check.py" "$O/out1.json" > "$O/harmonic_check.log" 2>&1; a=$?; "$PY" -B "$D/gaussian_check.py" "$O/out1.json" > "$O/gaussian_check.log" 2>&1; b=$?
tail -1 "$O/harmonic_check.log"; tail -1 "$O/gaussian_check.log"
if [ $a = 0 ] && [ $b = 0 ] && ! grep -q "^FAIL" "$O/harmonic_check.log" "$O/gaussian_check.log"; then echo "RESULT ALL PASSED"; else echo "RESULT FAILED"; exit 1; fi
