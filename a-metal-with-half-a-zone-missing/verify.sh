#!/bin/sh
# Runs the checks of the paper. Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
run() { log="logs/$1.log"; shift; "$P" -B "$@" > "$log" 2>&1 || bad=1; cat "$log"; }
run check check.py
for part in a b c; do run "check_torus_$part" check_torus.py "$part"; done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
