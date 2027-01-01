#!/bin/sh
# Runs the checks of the paper (Python 3 with numpy, about a minute, below 280 MB). PYTHON=... chooses another interpreter.
# New logs go to a temporary folder; the logs of our own runs stay in programs/logs.
cd "$(dirname "$0")/programs" || exit 1
out=$(mktemp -d); P="${PYTHON:-python3}"; bad=0
for n in couplings rounds star_torus; do
  echo "== $n"; "$P" -B "$n.py" > "$out/$n.log" 2>&1 || bad=1
  grep -nE "BAD|Traceback|Error" "$out/$n.log" && bad=1; tail -2 "$out/$n.log"
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
