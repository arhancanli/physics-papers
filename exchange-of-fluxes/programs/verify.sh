#!/bin/bash
# usage: bash verify.sh [PYTHON] [OUTFOLDER] [CXX]     all programs, one thread, below 300 MB, about seven minutes. Last line: RESULT ALL PASSED
# The exact programs (blocks, certificates) check finite statements used in the proofs. The others are floating-point tests. The proofs themselves have to be read.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; O=${2:-$H/logs}; CXX=${3:-c++}; mkdir -p "$O" || exit 1; O=$(cd "$O" && pwd); cd "$H" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1; bad=0
run() { log=$1; want=$2; shift 2; "$PY" -B "$@" > "$O/$log.txt" 2>&1; l=$(grep '^RESULT' "$O/$log.txt" | tail -1); if [ "$l" = "RESULT $want" ]; then echo "passed: $*"; else echo "FAILED: $* : $l"; bad=1; fi; }
echo "START $(date '+%Y-%m-%d %H:%M')"
echo "exact arithmetic"
run blocks_a "blocks_a: ALL EQUAL" blocks_a.py
run blocks_b "blocks_b: ALL EQUAL" blocks_b.py
run certificates_a "certificates_a: ALL OK" certificates_a.py
run certificates_b "certificates_b: ALL OK" certificates_b.py
run controls "controls: ALL REFUSED" controls.py
echo "floating point"
run distances "distances: AS IN THE PAPER" distances.py
run count_levels "count_levels: AS IN THE PAPER" count_levels.py
run spin_levels "spin_levels: EQUAL" spin_levels.py
run full_space_22 "full_space: EQUAL" full_space.py 2 2 999
run full_space_23 "full_space: EQUAL" full_space.py 2 3 999
run full_space_exchange_1 "full_space_exchange: AGREES, WRONG SIGNS DO NOT" full_space_exchange.py 2 3 12 60 0 1 1 odd
run full_space_exchange_2 "full_space_exchange: AGREES, WRONG SIGNS DO NOT" full_space_exchange.py 2 3 12 60 1 -1 1 even 6
run exchange_fermions "exchange_fermions: SIGNED SWAPS" exchange_fermions.py 24 6 5 4 0
run exchange_hops "exchange_hops: SIGNED SWAPS" exchange_hops.py 20 5 4
X=$(mktemp -d); "$CXX" -O2 -std=c++17 -o "$X/time_evolution" time_evolution.cpp && "$X/time_evolution" 38 12 9 16 0.04 0 1 > "$O/time_evolution.txt"; rm -rf "$X"
[ "$(tail -1 "$O/time_evolution.txt")" = "RESULT time_evolution: SIGNED SWAPS" ] && echo "passed: time_evolution 38 12 9 16 0.04 0 1" || { echo "FAILED: time_evolution"; bad=1; }
run weights_energy "weights_energy: AS IN THE PAPER" weights_energy.py
for d in 3 4 5 6 7; do run stability_$d "stability_test: finished" stability_test.py $d 6 1 0.1 0.2 0.3; done
run check_paper "check_paper: NUMBERS AS IN THE PAPER" check_paper.py "$O"
echo "END $(date '+%Y-%m-%d %H:%M')"
[ $bad = 0 ] && echo "RESULT ALL PASSED" || { echo "RESULT FAILED"; exit 1; }
