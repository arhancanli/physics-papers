#!/bin/sh
# Runs every check of the paper. Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; r=0
for x in "check_theorem.py" "check_dense.py" "check_break.py 8" "check_pairs.py"; do
  n=${x%%.py*}; "$P" -B $x > logs/$n.log 2>&1 || r=1; grep -E "^ok|FAILED|PASSED|Error|violations|theorem|control" logs/$n.log | cut -c1-200
done
exit $r
