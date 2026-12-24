#!/bin/sh
# Repeats the runs of the paper.   usage: sh verify.sh [OUTFOLDER]     PY=... chooses the Python, CC=... the C compiler.
# About one minute, one or two threads, less than 300 MB. Needs a C compiler and Python 3 with numpy and scipy.
# The programs check formulas on small systems. They do not verify the proofs.
here=$(cd "$(dirname "$0")" && pwd); out=${1:-out}; py=${PY:-python3}; cc=${CC:-cc}; bad=0
mkdir -p "$out" || exit 1
"$cc" -O2 -o "$out/lanczos_ball" "$here/programs/lanczos_ball.c" -lm || exit 1
run() { name=$1; shift; "$py" -B "$here/programs/$name.py" "$@" > "$out/$name.log" 2>&1; last=$(tail -n 1 "$out/$name.log"); echo "$name: $last"; case "$last" in "RESULT PASSED"*) ;; *) bad=1;; esac; }
run four_atoms
run seven_atoms "$out/lanczos_ball"
run large_balls
"$py" -B "$here/programs/figure.py" "$out/large_balls.log" > "$out/figure_code.txt" || bad=1
if [ $bad = 0 ]; then echo "ALL PROGRAMS GAVE THE EXPECTED RESULT"; else echo "SOME PROGRAM FAILED"; exit 1; fi
