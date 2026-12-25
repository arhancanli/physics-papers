#!/bin/sh
# Runs the programs and writes programs/logs/. PY selects the interpreter. This checks formulas and single steps in floating point; it does not verify the proofs.
# The controls contain a deliberate mistake (option --control). They must FAIL.
cd "$(dirname "$0")/programs" || exit 1
PY=${PY:-python3}; mkdir -p logs; bad=0
for f in identities one_photon nopair_sum green_functions compare; do
  "$PY" -B "$f.py" > "logs/$f.log" 2>&1
  if grep -q "^RESULT ok" "logs/$f.log"; then echo "$f: ok"; else echo "$f: FAIL"; bad=1; fi
done
for f in identities one_photon nopair_sum green_functions; do
  "$PY" -B "$f.py" --control > "logs/control_$f.log" 2>&1
  if grep -q "^RESULT fail" "logs/control_$f.log"; then echo "control $f: fails, as it must"; else echo "control $f: DID NOT FAIL"; bad=1; fi
done
if [ $bad -eq 0 ]; then echo "ALL CHECKS PASSED (formulas and single steps, not a proof)"; else echo "SOME CHECKS FAILED"; exit 1; fi
