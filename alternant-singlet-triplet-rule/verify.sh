#!/bin/sh
# Runs all checks (needs python3 with numpy and scipy; less than 300 MB, about ten minutes). PYTHON=... chooses the interpreter.
cd "$(dirname "$0")" || exit 1; P=${PYTHON:-python3}; r=0
if command -v shasum > /dev/null; then shasum -a 256 -c SHA256SUMS > /dev/null && echo "checksums ok" || { echo "checksums FAILED"; r=1; }; fi
export PYTHONDONTWRITEBYTECODE=1
for a in square.py rule.py molecules.py rings.py "search.py 2 1 25 .05 .1 .12 .2"; do $P programs/$a || r=1; done
[ $r = 0 ] && echo "ALL PASSED" || echo "SOMETHING FAILED"; exit $r
