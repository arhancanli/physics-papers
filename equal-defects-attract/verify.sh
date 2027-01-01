#!/bin/sh
# Runs every check of the paper, one program after the other. Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for x in sheet flake torus spins; do
  "$P" -B $x.py > logs/$x.log 2>&1 || bad=1
  tail -1 logs/$x.log
done
if [ $bad -eq 0 ]; then echo "all checks passed, all controls failed as they must"; else echo "FAILED, see programs/logs"; fi
exit $bad
