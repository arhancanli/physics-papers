#!/bin/sh
# Runs the two programs (Python 3 with numpy, scipy, mpmath), one after the other, below 280 MB. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in crossing_3d critical_points_2d; do
 echo "== $n"; "$P" -B "$n.py" > "logs/$n.log" 2>&1 || bad=1
 grep -nE "FAILED|Traceback|memory limit|no solution" "logs/$n.log" && bad=1
 grep -q "^PASSED" "logs/$n.log" || bad=1
 tail -2 "logs/$n.log"
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
