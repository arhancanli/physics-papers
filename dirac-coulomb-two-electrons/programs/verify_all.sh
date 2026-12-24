#!/bin/sh
# Runs all programs one after the other and writes logs/. PY selects the interpreter. Numerical and algebraic checks of single steps; not a verification of the proofs.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}; mkdir -p logs; bad=0
for f in exact_vector second_method width_estimate pair_shift radial_amplitude amplitude_limit amplitude_series windows; do
  "$PY" -B "$f.py" > "logs/$f.log" 2>&1
  if grep -q "^RESULT ok" "logs/$f.log"; then echo "$f: ok"; else echo "$f: FAIL"; bad=1; fi
done
if [ $bad -eq 0 ]; then echo "ALL CHECKS PASSED (checks of single steps, not a proof)"; else echo "SOME CHECKS FAILED"; exit 1; fi
