#!/bin/sh
# Runs the five programs one after the other (Python 3 with numpy, scipy and mpmath, below 280 MB, about one minute). PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in constants1 constants2 cells order layers; do
 echo "== $n"; $RUN "$P" -B "$n.py" > "logs/$n.log" 2>&1 || bad=1
 grep -nE "Traceback|AssertionError|STOP" "logs/$n.log" && bad=1
 if grep -q "RESULT: all passed" "logs/$n.log"; then echo "passed; false versions that failed as they must: $(grep -o CONTROL "logs/$n.log" | wc -l | tr -d ' ')"; else bad=1; echo "FAILED"; fi
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
