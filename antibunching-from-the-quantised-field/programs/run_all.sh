#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR   (every program writes OUTDIR/<name>.log; a program that fails stops the script)
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"
# A program that refuses because the computer is busy is started again after 20 seconds, at most 200 times.
run() { n=$1; p=$2; shift 2; w=0
  until "$PY" -I -B "$HERE/$p.py" "$@" > "$OUT/$n.log" 2>&1; do
    if grep -q '^REFUSED: ' "$OUT/$n.log" && [ $w -lt 200 ]; then w=$((w+1)); sleep 20; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
  done; echo "done $n"; }
run formulas formulas; run spectrum spectrum; run spectrum_second spectrum_second
run windows_atom_010 windows atom 0.1; run windows_atom_007 windows atom 0.07; run windows_atom_005 windows atom 0.05; run windows_oscillator windows oscillator 0.05
run windows_second_atom windows_second atom; run windows_second_oscillator windows_second oscillator
if [ -f "$HERE/figure.py" ]; then run figure figure "$OUT"; fi
echo "RESULT RUNS COMPLETE"
