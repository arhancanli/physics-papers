#!/bin/sh
# usage: sh verify.sh [python]      runs the four programs and compares with the last lines they must print
# The first two are the only ones that the proof uses.  Any problem, also a missing Python, ends with NOT VERIFIED and exit code 1.
PY="${1:-python3}"
HERE=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd) || { echo "NOT VERIFIED: folder not found"; exit 1; }
"$PY" -I -B -c 'import sys; assert sys.version_info >= (3, 9)' 2>/dev/null || { echo "NOT VERIFIED: no Python 3.9 or newer under the name $PY"; exit 1; }
"$PY" -I -B -c 'import mpmath, numpy, scipy' 2>/dev/null || { echo "NOT VERIFIED: install the packages in requirements.txt"; exit 1; }
TMP=$(mktemp -d) || { echo "NOT VERIFIED: no temporary folder"; exit 1; }
trap 'rm -rf "$TMP"' EXIT
bad=0; n=0
for p in constants_intervals constants_integers tests_classical tests_quantum; do
  "$PY" -I -B "$HERE/$p.py" > "$TMP/$p.log" 2>&1; code=$?
  if [ "$code" -eq 0 ] && [ "$(tail -n 1 "$TMP/$p.log")" = "RESULT ok" ] && ! grep -q "FAILED\|VIOLATED\|Traceback" "$TMP/$p.log"; then echo "passed  $p"; n=$((n+1))
  else echo "FAILED  $p (exit code $code)"; tail -n 5 "$TMP/$p.log"; bad=1; fi
done
if [ "$bad" -eq 0 ] && [ "$n" -eq 4 ]; then echo "ALL VERIFIED"; else echo "NOT VERIFIED"; exit 1; fi
