#!/bin/sh
# Runs all checks (needs python3 with numpy and scipy; less than 300 MB, a few minutes). PYTHON=... chooses the interpreter.
cd "$(dirname "$0")" || exit 1; P=${PYTHON:-python3}; r=0
if command -v shasum > /dev/null; then shasum -a 256 -c SHA256SUMS > /dev/null && echo "checksums ok" || { echo "checksums FAILED"; r=1; }; fi
$P programs/theorem.py || r=1
$P programs/minor.py || r=1
for a in "2 4 p" "2 6 p" "2 8 p" "4 4 p" "2 4 o" "2 5 o" "2 6 o" "2 7 o" "2 8 o" "4 4 o"; do $P programs/ladders.py $a || r=1; done
[ $r = 0 ] && echo "ALL PASSED" || echo "SOMETHING FAILED"; exit $r
