#!/bin/sh
# Usage: sh run_all.sh [python]
# Runs the three programs, writes their output to the folder new_output, and checks the result lines.
PY=${1:-python3}
cd "$(dirname "$0")" || exit 1
mkdir -p new_output
bad=0
for c in check_trimer check_vortex check_spectrum; do
  "$PY" -I "$c.py" > "new_output/$c.txt" 2>&1 || bad=1
  tail -n 1 "new_output/$c.txt"
  [ "$(tail -n 1 "new_output/$c.txt")" = "$(tail -n 1 "output/$c.txt")" ] || { echo "result line differs from output/$c.txt"; bad=1; }
done
[ $bad = 0 ] && echo "ALL OK" || { echo "FAILED"; exit 1; }
