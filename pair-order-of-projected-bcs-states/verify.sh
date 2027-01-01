#!/bin/sh
# Runs every check of the paper. Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for job in "check.py 25" "bounds.py 6" "table.py" "nodal.py" "nodes.py" "singlets.py"; do
  n="${job%%.py*}"; "$P" -B $job > "logs/$n.log" 2>&1 || bad=1; cat "logs/$n.log"
done
sh doubles.sh short || bad=1
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
