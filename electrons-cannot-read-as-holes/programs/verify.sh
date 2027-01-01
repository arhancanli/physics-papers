#!/bin/bash
# bash programs/verify.sh [python3] [OUTFOLDER]   runs both programs; the five controls must FAIL
PY=${1:-python3}; OUT=${2:-$(mktemp -d)}; H=$(cd "$(dirname "$0")" && pwd); export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1; bad=0
"$PY" -B "$H/disc.py" > "$OUT/disc.log" 2>&1 && tail -1 "$OUT/disc.log" | grep -qx PASS && echo "disc.py passed" || { echo "disc.py FAILED"; bad=1; }
"$PY" -B "$H/film.py" > "$OUT/film.log" 2>&1 && tail -1 "$OUT/film.log" | grep -qx PASS && echo "film.py passed" || { echo "film.py FAILED"; bad=1; }
for k in 1 2 3 4 5; do "$PY" -B "$H/film.py" control $k > "$OUT/control$k.log" 2>&1; r=$?; if [ $r = 1 ] && tail -1 "$OUT/control$k.log" | grep -qx FAIL && grep -q "^control $k" "$OUT/control$k.log"; then echo "control $k failed as it must"; else echo "control $k DID NOT FAIL AS EXPECTED"; bad=1; fi; done
echo "logs in $OUT"; [ $bad = 0 ] && echo "RESULT ALL PASSED" || { echo "RESULT FAILED"; exit 1; }
