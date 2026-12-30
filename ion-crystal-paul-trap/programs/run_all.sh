#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR [JOBS]    everything again: Theorem A and B by both programs, then the tests. JOBS = processes at a time (default 4).
# With 4 processes about 20 minutes; every process needs less than 100 MB. Needs a C++17 compiler (c++). Finished cells in OUTDIR are kept.
PY=${1:-python3}; OUT=${2:-out}; J=${3:-4}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd); BINDIR=$(mktemp -d); export BINDIR
for f in nfball b_normal nf period_map; do "${CXX:-c++}" -std=c++17 -O3 -ffp-contract=off "$HERE/$f.cpp" -o "$BINDIR/$f" || { echo "RESULT FAILED: compiler"; exit 1; }; done
# A program that refuses because the computer is busy (or a stop file exists) is started again after 20 seconds, at most 500 times.
run() { n=$1; shift; k=0
  until "$@" > "$OUT/$n.log" 2>&1; do
    if grep -q '^REFUSED\|^STOPPED' "$OUT/$n.log" && [ $k -lt 500 ]; then k=$((k+1)); sleep 20; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
  done; }
half() { i=$1; for b in 1 2 3 4; do for p in B A; do run run_${p}${b}_$i "$PY" -I -B "$HERE/region.py" $p "$OUT/$p${b}_$i.txt" $b $i $J || return 1; done; done
  run run_twB_$i "$PY" -I -B "$HERE/twist_region.py" B "$OUT/twistB_$i.txt" 0.1 0.4 120 0.0125 0.09 10 0.04 $i $J || return 1
  run run_twA_$i "$PY" -I -B "$HERE/twist_region.py" A "$OUT/twistA_$i.txt" 0.1 0.4 60 0.0125 0.09 10 0.04 $i $J; }
i=0; while [ $i -lt $J ]; do half $i & i=$((i+1)); done; wait
for p in A B; do run run_${p}ex "$PY" -I -B "$HERE/region.py" $p "$OUT/${p}ex.txt" ex 0 1; done
sh "$HERE/summary.sh" "$PY" "$OUT"; run tests sh "$HERE/tests.sh" "$PY" "$OUT"
rm -f "$OUT"/run_*.log; rm -r "$BINDIR"; echo "RESULT RUNS COMPLETE"
