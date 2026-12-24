#!/bin/sh
# usage: sh verify_all.sh PYTHON        run all checks (about two minutes, one thread, below 100 MB)
#        sh verify_all.sh PYTHON logs   only look at the reference logs
# These are numerical tests in floating point. They do not verify the proofs.
cd "$(dirname "$0")" || exit 1
PY=${1:-python3}; OUT=${OUT:-out}; if [ "$2" = logs ]; then OUT=logs; else mkdir -p "$OUT"; fi
export OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1
if [ "$2" != logs ]; then
 "$PY" -B bounce_1.py > "$OUT/bounce_1.log" 2>&1
 "$PY" -B bounce_2.py "$OUT/bounce_1.log" > "$OUT/bounce_2.log" 2>&1
 "$PY" -B inequalities.py > "$OUT/inequalities.log" 2>&1
 "$PY" -B watched_decay.py 1.0 0.08 0.06,0.05,0.042,0.035,0.03 0.3,3 96 24 > "$OUT/watched_decay_08.log" 2>&1
 "$PY" -B watched_decay.py 1.0 0.05 0.06,0.05,0.042,0.035,0.03 0.3,3 96 24 > "$OUT/watched_decay_05.log" 2>&1
fi
n=0
for f in bounce_1 bounce_2 inequalities watched_decay_08 watched_decay_05; do
 if grep -q "^RESULT .* bad = 0" "$OUT/$f.log" && ! grep -q "Traceback\|Error" "$OUT/$f.log"; then n=$((n+1)); else echo "NOT PASSED: $f"; fi
done
if [ $n -eq 5 ]; then if [ "$2" = logs ]; then echo "LOGS COMPLETE"; else echo "ALL CHECKS PASSED"; fi; else exit 1; fi
