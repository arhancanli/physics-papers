#!/bin/sh
# usage: sh programs/run_all.sh PYTHON OUTFOLDER      for example  sh programs/run_all.sh python3 out
set -e
here=$(cd "$(dirname "$0")" && pwd)
py=${1:?name a python interpreter}
out=${2:?name an output folder}
mkdir -p "$out"
for p in check_inequality check_exchange constants figures; do
  "$py" -I -B "$here/$p.py" > "$out/$p.log"
  tail -n 1 "$out/$p.log" | sed "s/^/$p: /"
  tail -n 1 "$out/$p.log" | grep -q "RESULT PASSED\|RESULT DONE"
done
echo "ALL PROGRAMS GAVE THE EXPECTED RESULT"
