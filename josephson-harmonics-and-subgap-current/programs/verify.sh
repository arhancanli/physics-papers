#!/bin/bash
# verify.sh PYTHON OUTFOLDER : runs the three programs (numpy needed), a few minutes, below 280 MB. Last line: RESULT ALL PASSED
set -u; PY=${1:?python}; O=${2:?folder for the output}; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$O"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
rm -f "$O/out1.json" "$O/out2.json"; f=0
"$PY" -B "$D/series_check.py" "$O/out1.json" > "$O/series_check.log" 2>&1 || f=1
"$PY" -B "$D/transport_check.py" "$O/out2.json" > "$O/transport_check.log" 2>&1 || f=1
"$PY" -B "$D/scattering_check.py" "$O/out2.json" > "$O/scattering_check.log" 2>&1 || f=1
for n in series transport scattering; do tail -1 "$O/${n}_check.log"; grep -q "^RESULT ${n}_check PASSED" "$O/${n}_check.log" || f=1; done
if [ $f = 0 ] && ! grep -q "^FAIL" "$O"/*_check.log; then echo "RESULT ALL PASSED"; else echo "RESULT FAILED"; exit 1; fi
