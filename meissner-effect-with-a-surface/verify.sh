#!/bin/sh
# Runs the two programs one after the other (Python 3 with numpy and scipy, about two minutes, below 280 MB).
# PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in parts slabs; do
 $RUN "$P" -B "$n.py" > "logs/$n.log" 2>&1 || bad=1
 grep -nE "^BAD|Traceback" "logs/$n.log" && bad=1
 grep -q "; 0 bad$" "logs/$n.log" || bad=1
 echo "$n: $(grep -c '^ok' "logs/$n.log") checks ok, of these $(grep -c '^ok  control' "logs/$n.log") false versions that failed as they must"
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
