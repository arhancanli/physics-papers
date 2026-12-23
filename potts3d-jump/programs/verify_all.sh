#!/bin/bash
# Repeats all runs of the paper in short parts. usage: ./verify_all.sh [part ...]   parts: sums build p1 p2 q6 controls small mc ; no argument = all
# needs: a C++17 compiler (CXX, default c++), python3 (PY) with python-flint, numpy and scipy. One process at a time; program 3 needs up to 900 MB of memory, all others less than 200 MB.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}; CXX=${CXX:-c++}; O=${OUT:-./out}; mkdir -p "$O"; C=../certificates; F=""; for q in $(seq 7 24); do F="$F $C/cert_q$q.txt"; done
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
all() { for q in $(seq 7 24); do [ "$(grep -c "RESULT.* q = $q  level $2 .*: VERIFIED" "$1")" = 1 ] || return 1; done; }   # every q, at the level 1/2
bad=0; say() { echo "$1 : $2"; [ "$2" = PASSED ] || bad=1; }
for part in ${@:-sums build p1 p2 q6 controls small mc}; do case $part in
sums) (cd .. && shasum -a 256 -c SHA256SUMS > /dev/null 2>&1) && say "checksums" PASSED || say "checksums" FAILED;;
build) $CXX -O2 -std=c++17 -ffp-contract=off prog2.cpp -o "$O/prog2" && $CXX -O2 -std=c++17 montecarlo.cpp -o "$O/montecarlo" && say "build" PASSED || say "build" FAILED;;
p1) $PY -I -B prog1.py J formula $F > "$O/program1.log" 2>&1 && all "$O/program1.log" 1/2 && say "program 1" PASSED || say "program 1" FAILED; tail -1 "$O/program1.log";;
p2) "$O/prog2" J formula $F > "$O/program2.log" 2>&1 && all "$O/program2.log" 0.500000 && say "program 2" PASSED || say "program 2" FAILED; tail -1 "$O/program2.log";;
q6) PY="$PY" CXX="$CXX" OUT="$O" ./verify_q6.sh && say "six colours" PASSED || say "six colours" FAILED;;
controls) $PY -I -B controls.py "$O/prog2" "$O" > "$O/controls.log" 2>&1 && say "controls (all must be refused)" PASSED || say "controls" FAILED; tail -1 "$O/controls.log";;
small) $PY -I -B small_tests.py > "$O/small_tests.log" 2>&1 && say "small exact tests" PASSED || say "small exact tests" FAILED; tail -1 "$O/small_tests.log";;
mc) "$O/montecarlo" 7 24 3000 1000 0.7600 0.7800 0.8000 > "$O/montecarlo.log" 2>&1 && say "Monte Carlo illustration (no test)" PASSED || say "Monte Carlo" FAILED; cut -d'(' -f1 "$O/montecarlo.log";;
*) echo "unknown part $part"; bad=1;; esac; done
[ $bad = 0 ] && echo "ALL REQUESTED PARTS PASSED" || { echo "SOMETHING FAILED"; exit 1; }
