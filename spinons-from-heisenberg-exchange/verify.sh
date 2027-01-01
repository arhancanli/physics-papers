#!/bin/sh
# Runs the checks of the paper (Python 3 with numpy, about two minutes, below 280 MB). PYTHON=... chooses another interpreter.
# target_kagome2.py (about 350 MB) is run only with: ./verify.sh all
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
run() { "$P" -B "$1.py" > "logs/$1.log" 2>&1 || bad=1; grep -nE "WRONG|BAD |FAILED|SOME BAD|Traceback" "logs/$1.log" && bad=1; tail -2 "logs/$1.log"; }
for n in soluble_model chain count gadgets gadgets2 target_kagome; do echo "== $n"; run $n; done
[ "$1" = all ] && { echo "== target_kagome2"; run target_kagome2; }
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
