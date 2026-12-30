#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR   every program writes OUTDIR/<name>.log; a program that fails stops the script.  Needs a C++ compiler (c++).
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; BIN=$(mktemp -d)
"${CXX:-c++}" -O3 -ffast-math "$HERE/fullfield.cpp" -o "$BIN/fullfield" || { echo "RESULT FAILED: compiler"; exit 1; }
# A program that refuses because the computer is busy is started again after 20 seconds, at most 200 times.
run() { n=$1; shift; k=0
  until "$@" > "$OUT/$n.log" 2>&1; do
    if grep -q '^REFUSED: ' "$OUT/$n.log" && [ $k -lt 200 ]; then k=$((k+1)); sleep 20; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
  done; echo "done $n"; }
cat > "$BIN/full.sh" <<X
"$PY" -I -B -c "import sys; sys.path.insert(0, '$HERE'); from guard import guard; guard()" || exit 75
for a in "0.2e-6 1e-9 1e-10 900 .025 1 .0003 0.7 0 12 1" "0.2e-6 1e-9 1e-10 1000 .025 1 .0003 0.7 0 12 1" "0.2e-6 1e-9 1e-10 1100 .025 1 .0003 2.1 0 12 1" "0.2e-6 -1e-9 1e-10 1000 .025 1 .0003 0.7 0 12 -1"; do echo "\$a"; "$BIN/fullfield" \$a || exit 1; done; echo "RESULT done"
X
for n in ${ONLY:-bound_mp bound_arb controls check motion fullfield}; do
  if [ $n = fullfield ]; then run $n sh "$BIN/full.sh"; else run $n "$PY" -I -B "$HERE/$n.py"; fi
done
rm -r "$BIN"; echo "RESULT RUNS COMPLETE"
