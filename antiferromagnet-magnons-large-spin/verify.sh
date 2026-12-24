#!/bin/sh
# Runs all programs and writes programs/logs/. PY selects the interpreter. Checks of constants and single steps, not a verification of the proofs.
cd "$(dirname "$0")/programs" || exit 1
PY=${PY:-python3}; mkdir -p logs; bad=0
for f in constants magnon_integrals window_curves noise_channel exact_small_systems; do
  "$PY" -B "$f.py" > "logs/$f.log" 2>&1
  if grep -q "^RESULT ok" "logs/$f.log"; then echo "$f: ok"; else echo "$f: FAIL"; bad=1; fi
done
if [ $bad -eq 0 ]; then echo "ALL CHECKS PASSED (checks of constants and single steps, not a proof)"; else echo "SOME CHECKS FAILED"; exit 1; fi
