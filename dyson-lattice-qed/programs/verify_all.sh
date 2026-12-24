#!/bin/sh
# Runs the four numerical tests and writes their output to logs/. This does not verify the proofs.
PY="${PY:-python3}"; H="$(cd "$(dirname "$0")" && pwd)"; bad=0; mkdir -p "$H/logs"
for p in signs lump second_order orders; do
  "$PY" -B "$H/$p.py" > "$H/logs/$p.log" 2>&1 || bad=1
  tail -1 "$H/logs/$p.log"; grep -q "^RESULT $p passed" "$H/logs/$p.log" || bad=1
done
if [ $bad = 0 ]; then echo "ALL TESTS PASSED (numerical tests, not a proof)"; else echo "SOMETHING FAILED"; fi
exit $bad
