#!/bin/sh
# Runs every check of the paper. Needs Python 3 with numpy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for job in "rules.py 20" "states.py 10" "loops.py"; do
  n="${job%%.py*}"; "$P" -B $job > "logs/$n.log" 2>&1 || bad=1; cat "logs/$n.log"
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
