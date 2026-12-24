#!/bin/sh
# usage: sh verify_all.sh PYTHON        run the checks (about half a minute, one thread, below 250 MB)
#        sh verify_all.sh PYTHON logs   only look at the reference logs
# These are numerical tests in floating point. They do not verify the proofs.
cd "$(dirname "$0")" || exit 1
PY=${1:-python3}; OUT=${OUT:-out}; if [ "$2" = logs ]; then OUT=logs; else mkdir -p "$OUT"; fi
export OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1
if [ "$2" != logs ]; then
 for p in exact_chain identities main_term; do "$PY" -B $p.py > "$OUT/$p.log" 2>&1; done
 sh run_mc.sh test > "$OUT/chain_mc.log" 2>&1
fi
n=0
for f in exact_chain identities main_term; do
 if grep -q "^RESULT .*passed" "$OUT/$f.log" && ! grep -q "Traceback\|Error\|FAILED\|DIFFERENT" "$OUT/$f.log"; then n=$((n+1)); else echo "NOT PASSED: $f"; fi
done
if [ "$2" = logs ]; then grep -q "^RESULT chain_mc done" "$OUT/chain_mc.log" && n=$((n+1))
else # exact values for n = 12, z = 4: tau ratio 0.458767, R_n 0.346431
 awk '/^MC z=4 n=12/ {a=$9-0.458767; b=$14-0.346431; if (a<0) a=-a; if (b<0) b=-b; if (a<0.01 && b<0.005) ok=1} END {exit !ok}' "$OUT/chain_mc.log" && n=$((n+1)) || echo "NOT PASSED: chain_mc"
fi
if [ $n -eq 4 ]; then if [ "$2" = logs ]; then echo "LOGS COMPLETE"; else echo "ALL CHECKS PASSED"; fi; else exit 1; fi
