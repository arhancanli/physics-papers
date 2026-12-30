#!/bin/sh
# verify.sh [python]   runs both programs with their controls; the last line must be RESULT ALL PASSED (about ten seconds, below 300 MB)
PY=${1:-python3}; D=$(cd "$(dirname "$0")" && pwd); FAILED=0; W=$(mktemp)
for p in random_graphs tori_and_controls; do
  echo "== $p.py"
  if "$PY" -B "$D/$p.py" > "$W" 2>/dev/null; then cat "$W"; else cat "$W"; echo "STEP FAILED"; FAILED=1; fi
  grep -q "^RESULT PASS$" "$W" || FAILED=1
  grep -q "BAD" "$W" && FAILED=1
done
rm -f "$W"
[ $FAILED = 0 ] && echo "RESULT ALL PASSED" || { echo "RESULT FAILED"; exit 1; }
