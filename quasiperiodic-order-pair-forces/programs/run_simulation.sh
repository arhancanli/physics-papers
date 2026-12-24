#!/bin/sh
# usage: sh programs/run_simulation.sh OUTFOLDER   (repeats Table 3 of the paper; about a minute, one thread, less than 20 MB)
set -e
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?name an output folder}
mkdir -p "$out"
cc -O2 -o "$out/simulate" "$here/simulate.c" -lm
: > "$out/simulate.log"
for row in "4 200000" "6 100000" "8 60000" "12 30000"; do
  set -- $row
  "$out/simulate" "$1" 13 0.6 2.329 0.80 0.5 2 "$2" 1 | tee -a "$out/simulate.log"
done
echo "RESULT DONE" | tee -a "$out/simulate.log"
