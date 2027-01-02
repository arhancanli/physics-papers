#!/bin/sh
# Runs every check of the paper (about one minute, below 150 MB). Needs Python 3 with numpy and scipy.
# PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in one_cut inputs beams tables; do
  $RUN "$P" -B "$n.py" > "logs/$n.log" 2>&1 || bad=1
  cat "logs/$n.log"; grep -q "^ALL OK" "logs/$n.log" || bad=1; grep -qE "FAIL|Traceback" "logs/$n.log" && bad=1
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
