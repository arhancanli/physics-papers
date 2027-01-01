#!/bin/sh
# runs every check; needs python3 with numpy and scipy. Set PYTHON to choose the interpreter.
cd "$(dirname "$0")" || exit 1
P=${PYTHON:-python3}; bad=0
for f in film strip zero island arms plate field monotone; do
  $P -B $f.py > $f.log 2>&1; tail -1 $f.log; grep -q "^$f.py PASSED" $f.log || bad=1
done
[ $bad = 0 ] && echo "ALL PASSED" || { echo "SOMETHING FAILED"; exit 1; }
