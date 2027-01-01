#!/bin/sh
# Runs every check of the paper. Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"
"$P" -B theorems.py square4,8 line4,6 top5,8 face6,12 > logs/theorems.log; a=$?; cut -c1-200 logs/theorems.log
"$P" -B own_check.py ball layers cool square > logs/own_check.log; b=$?; cut -c1-200 logs/own_check.log
e=0; : > logs/mixed.log; for p in ident plating cool decay bar; do "$P" -B mixed.py $p >> logs/mixed.log || e=1; done; cut -c1-200 logs/mixed.log
"$P" -B theorems.py --damage > logs/damaged.log; c=$?   # a wrong sign in the formula of Theorem 4: has to be refused
[ $c -ne 0 ] && echo "control: the damaged formula is refused" || echo "CONTROL DID NOT FAIL"
[ $a -eq 0 ] && [ $b -eq 0 ] && [ $e -eq 0 ] && [ $c -ne 0 ] && echo "verify.sh: all checks passed"
