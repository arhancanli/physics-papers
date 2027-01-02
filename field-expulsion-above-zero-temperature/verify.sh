#!/bin/sh
# Runs the six programs one after the other (Python 3 with numpy and mpmath, about four minutes, below 280 MB). PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in criterion bound bond walls columns letters; do
 echo "== $n"; $RUN "$P" -B "$n.py" > "logs/$n.log" 2>&1 || bad=1
 grep -nE "^FAIL|FAILED|Traceback" "logs/$n.log" && bad=1
 grep -q "RESULT: all passed" "logs/$n.log" || bad=1
 echo "$(grep -c '^PASS' "logs/$n.log") checks passed, of these $(grep -c '^PASS control' "logs/$n.log") false versions that failed as they must"
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
