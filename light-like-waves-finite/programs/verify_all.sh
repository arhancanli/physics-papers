#!/bin/sh
# Runs the two programs for the certified numbers, writes their output to out/ and compares it with logs/.
# usage: sh verify_all.sh [python]          exit status 0 only if both programs report PASS
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; mkdir -p out; st=0
for f in constants_ball constants_integer; do
  "$PY" -I "$f.py" > "out/$f.log" 2>&1 || st=1
  grep '^RESULT' "out/$f.log" || { echo "RESULT $f: no result, see out/$f.log"; st=1; }
  if cmp -s "out/$f.log" "logs/$f.log"; then echo "    same output as logs/$f.log"; else echo "    output differs from logs/$f.log; compare the two files"; fi
done
[ $st -eq 0 ] && echo "ALL VERIFIED" || echo "FAILED"
exit $st
