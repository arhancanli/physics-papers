#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER      all programs, one after the other: about five minutes, one thread, below 200 MB. numpy and scipy needed. Last line: RESULT ALL PASSED
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:?outfolder}; mkdir -p "$O" || exit 1; O=$(cd "$O" && pwd); cd "$H" || exit 1; F=0
echo "START $(date '+%Y-%m-%d %H:%M')"
step(){ # name, last line that must appear
  if "$PY" -B "$H/$1.py" > "$O/$1.log" 2>&1 && [ "$(tail -1 "$O/$1.log")" = "$2" ]; then echo "passed: $1"; else echo "FAILED: $1"; F=1; fi; }
step arithmetic "ARITHMETIC PASSED"
step constants_a "CONSTANTS A PASSED"
step constants_b "CONSTANTS B PASSED"
step tests "TESTS PASSED, 4 controls refused"
grep -h '^v_1' "$O/constants_a.log" "$O/constants_b.log"
echo "END $(date '+%Y-%m-%d %H:%M')"
if [ $F = 0 ]; then echo "RESULT ALL PASSED"; else echo "RESULT FAILED"; exit 1; fi
