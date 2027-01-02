#!/bin/sh
# Runs the two programs one after the other (Python 3 with numpy and scipy, below 280 MB, one to three minutes). PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in contact rotors; do
 echo "== $n"; $RUN "$P" -B "$n.py" > "logs/$n.log" 2>&1 || bad=1
 grep -nE "Traceback|Error|STOP" "logs/$n.log" && bad=1
 if grep -q "RESULT: all passed" "logs/$n.log"; then echo "passed; $(grep "controls that fail" "logs/$n.log")"; else bad=1; echo "FAILED"; fi
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
