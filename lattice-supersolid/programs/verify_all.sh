#!/bin/sh
# Runs the three programs behind the computer-assisted steps, writes their output to out/ and compares it with logs/.
# usage: sh verify_all.sh [python]          exit status 0 only if every program reports success
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1; mkdir -p out; st=0
for f in constants criterion_exact criterion_full; do
  "$PY" -I "$f.py" > "out/$f.log" 2> "out/$f.err" || st=1
  grep '^RESULT' "out/$f.log" || { echo "RESULT $f: no result, see out/$f.log and out/$f.err"; st=1; }
  if cmp -s "out/$f.log" "logs/$f.log"; then echo "    same output as logs/$f.log"; else echo "    output differs from logs/$f.log; compare the two files"; fi
done
[ $st -eq 0 ] && echo "ALL VERIFIED" || echo "FAILED"
exit $st
