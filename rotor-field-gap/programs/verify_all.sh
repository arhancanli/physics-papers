#!/bin/sh
# Runs the pieces listed in pieces.txt one after another, writes out/NAME.log and out/NAME.exit, and compares the output with logs/.
# usage: sh verify_all.sh [python]      about 5 minutes, at most 300 MB
# A piece that has finished is not run again; delete out/ to start from the beginning.
# Last line ALL VERIFIED and exit status 0 only if every piece has finished, every program succeeds and every control is refused.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"
"$PY" -c 'import numpy, scipy, mpmath, flint' || { echo "FAILED: no working python with the packages of requirements.txt ($PY)"; exit 1; }
OMP_NUM_THREADS=2; OPENBLAS_NUM_THREADS=2; VECLIB_MAXIMUM_THREADS=2; export OMP_NUM_THREADS OPENBLAS_NUM_THREADS VECLIB_MAXIMUM_THREADS
mkdir -p out || exit 1
bad=0; n=0
while read -r name prog arg <&3; do
  [ -n "$name" ] || continue
  n=$((n+1))
  if [ ! -e "out/$name.exit" ]; then
    "$PY" -B "./$prog.py" $arg > "out/$name.log" 2>&1; r=$?
    [ $r -ge 128 ] && { echo "$name: interrupted"; bad=1; continue; }
    echo $r > "out/$name.exit"
  fi
  r=$(cat "out/$name.exit")
  case $name in
    control_*) if [ "$r" = 1 ] && [ "$(tail -1 "out/$name.log")" = REFUSED ]; then m="control refused"; else m="CONTROL NOT REFUSED"; bad=1; fi ;;
    *) if [ "$r" = 0 ] && tail -1 "out/$name.log" | grep -q '^RESULT .* PASS$' && ! grep -q 'FAIL\|BAD' "out/$name.log"; then m=$(tail -1 "out/$name.log"); else m="PROGRAM FAILED"; bad=1; fi ;;
  esac
  if "$PY" -B ./compare_logs.py "out/$name.log" "logs/$name.log"; then c="agrees with logs/"; else c="differs from logs/, compare"; fi
  echo "$name: $m ($c)"
done 3< pieces.txt
[ "$n" = 38 ] || { echo "pieces.txt: $n pieces instead of 38"; bad=1; }
if [ "$bad" = 0 ]; then echo "ALL VERIFIED"; else echo "FAILED OR INCOMPLETE"; fi
exit $bad
