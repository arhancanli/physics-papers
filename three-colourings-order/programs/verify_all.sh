#!/bin/bash
# Repeats all runs of the paper in short parts. usage: ./verify_all.sh [part ...]   parts: sums build p1 p2 controls small mc ; no argument = all
# needs: a C++17 compiler (CXX, default c++), python3 (PY) with python-flint, numpy and scipy. One process at a time, below 300 MB.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}; CXX=${CXX:-c++}; O=${OUT:-./out}; mkdir -p "$O"; export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
bad=0; say() { echo "$1 : $2"; [ "$2" = PASSED ] || bad=1; }
sim() { rm -f "$O/montecarlo.log"; for a in "rule 8 0 2000" "rule 12 0 2000" "rule 16 0 1500" "rule 8 0.125 2000" "rule 12 0.125 2000 picture" "rule 16 0.125 1500" "free 8 0.125 2000" "free 12 0.125 2000" "free 16 0.125 1500"; do $PY -I -B montecarlo.py $a >> "$O/montecarlo.log" 2>&1 || return 1; done; }
for part in ${@:-sums build p1 p2 controls small mc}; do case $part in
sums) (cd .. && shasum -a 256 -c SHA256SUMS > /dev/null 2>&1) && say "checksums" PASSED || say "checksums" FAILED;;
build) $CXX -O2 -std=c++17 prog2.cpp -o "$O/prog2" && say "build" PASSED || say "build" FAILED;;
p1) $PY -I -B prog1.py claims.txt > "$O/program1.log" 2>&1 && grep -q "RESULT program 1: ALL CLAIMS VERIFIED" "$O/program1.log" && say "program 1" PASSED || say "program 1" FAILED; tail -2 "$O/program1.log";;
p2) "$O/prog2" claims.txt > "$O/program2.log" 2>&1 && grep -q "RESULT program 2: ALL CLAIMS VERIFIED" "$O/program2.log" && say "program 2" PASSED || say "program 2" FAILED; tail -2 "$O/program2.log";;
controls) $PY -I -B controls.py "$O/prog2" "$O" > "$O/controls.log" 2>&1 && grep -q "RESULT controls: 18 altered inputs, 0 wrong answers" "$O/controls.log" && say "controls (all must be refused)" PASSED || say "controls" FAILED; tail -1 "$O/controls.log";;
small) $PY -I -B small_tests.py > "$O/small_tests.log" 2>&1 && grep -q "RESULT small tests: all passed" "$O/small_tests.log" && say "small tests" PASSED || say "small tests" FAILED; tail -1 "$O/small_tests.log";;
mc) sim && [ "$(grep -c RESULT "$O/montecarlo.log")" = 9 ] && say "simulation (illustration, no test)" PASSED || say "simulation" FAILED; grep -h RESULT "$O/montecarlo.log";;
*) echo "unknown part $part"; bad=1;; esac; done
[ $bad = 0 ] && echo "ALL REQUESTED PARTS PASSED" || { echo "SOMETHING FAILED"; exit 1; }
