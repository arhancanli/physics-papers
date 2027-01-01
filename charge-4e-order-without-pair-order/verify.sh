#!/bin/sh
# Runs every check of the paper. Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for job in "ring_rule.py" "lemmas.py 1 8" "rings.py 1 3" "charge.py 1 12" "phases.py"; do
  n="${job%%.py*}"; "$P" -B $job > "logs/$n.log" 2>&1 || bad=1; cat "logs/$n.log"
  grep -qE "VIOLATION|violations [1-9]|DID NOT FAIL" "logs/$n.log" && bad=1
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
