#!/bin/sh
# Repeats the runs of the paper.   usage: sh verify.sh [OUTFOLDER]     PY=... chooses the Python; FULL=1 also runs the balls with 5497 and 9093 atoms.
# About one minute (FULL=1: about six), one or two threads, less than 300 MB. Needs Python 3 with numpy and scipy.
# The programs check formulas on small systems. They do not verify the proofs.
here=$(cd "$(dirname "$0")" && pwd); out=${1:-out}; py=${PY:-python3}; bad=0
mkdir -p "$out" || exit 1
run() { log=$1; name=$2; shift 2; "$py" -B "$here/programs/$name.py" "$@" > "$out/$log.log" 2>&1; last=$(tail -n 1 "$out/$log.log"); echo "$log: $last"; case "$last" in "RESULT PASSED"*) ;; *) bad=1;; esac; }
if [ "${FULL:-0}" = 1 ]; then R="5 7 9 11 13"; else R="5 7 9"; fi
run constants constants
run small_cluster small_cluster
for e in 3 6 10; do run "static_balls_eps$e" static_balls $e $R; done
"$py" -B "$here/programs/figure.py" "$out/static_balls_eps3.log" "$out/static_balls_eps6.log" "$out/static_balls_eps10.log" > "$out/figure_code.txt" || bad=1
if [ $bad = 0 ]; then echo "ALL PROGRAMS GAVE THE EXPECTED RESULT"; else echo "SOME PROGRAM FAILED"; exit 1; fi
