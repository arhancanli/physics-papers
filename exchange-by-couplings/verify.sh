#!/bin/sh
# Runs the checks of the paper (Python 3 with numpy, about five minutes, below 280 MB). PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
run() { L="logs/$1${2:+_$2}.log"; "$P" -B "$1.py" $2 > "$L" 2>&1 || bad=1; grep -nE "WRONG|FAILED|Traceback|stop" "$L" && bad=1; tail -1 "$L"; }
for n in spin_check walls steer "exchange two" "exchange plus" "exchange minus"; do echo "== $n"; set -- $n; run $1 $2; done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
