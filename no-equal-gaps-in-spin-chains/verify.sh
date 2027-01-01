#!/bin/sh
# Runs every check of the paper (about a minute, below 300 MB). Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in mod_q enclosure second_order variance; do
  "$P" -B $n.py > "logs/$n.log" 2>&1 || bad=1; cat "logs/$n.log"
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
