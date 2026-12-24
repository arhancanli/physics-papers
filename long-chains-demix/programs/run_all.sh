#!/bin/sh
# usage: sh programs/run_all.sh PYTHON OUTDIR [colours]     (from the folder that contains this README)
set -u
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT" || exit 1; bad=0
for f in check_constants check_lemmas; do
  if "$PY" -I -B "$HERE/$f.py" > "$OUT/$f.log" 2>&1; then tail -1 "$OUT/$f.log"; else echo "FAILED: $f"; bad=1; fi
done
if [ "${3:-}" = colours ]; then
  cc -O2 -o "$OUT/colours" "$HERE/colours.c" -lm || { echo "FAILED: compiler"; exit 1; }
  : > "$OUT/colours.log"
  for a in "cube 32 8" "cube 32 64" "rod 32 4" "rod 32 8" "rod 32 16" "stair 24 4" "stair 24 8" "stair 48 16" "stair 48 24" "coil 32 8" "coil 32 32" "coil 32 64" "coil 32 128" "coil 32 256" "plate 32 16" "plate 32 64" "plate 32 256"; do
    for seed in 1 2 3; do "$OUT/colours" $a 1500 $seed >> "$OUT/colours.log" || { echo "FAILED: colours $a"; bad=1; }; done
  done
  echo "colours: $(wc -l < "$OUT/colours.log" | tr -d ' ') lines (floating point, an illustration)"
fi
[ $bad = 0 ] && echo "ALL PROGRAMS GAVE THE EXPECTED RESULT" || { echo "PROBLEM"; exit 1; }
