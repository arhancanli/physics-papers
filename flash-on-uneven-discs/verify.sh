#!/bin/sh
# Runs every check of the paper. Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"
"$P" -B verify.py > logs/verify.log; a=$?; cat logs/verify.log
"$P" -B second_check.py > logs/second_check.log; b=$?; cat logs/second_check.log
[ $a -eq 0 ] && [ $b -eq 0 ]
