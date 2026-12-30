#!/bin/sh
# usage: sh verify.sh PYTHON CXX [OUTFOLDER]      (default: python3 c++ ./out)      last line: RESULT ALL PASSED
# about 8 minutes with one thread, below 200 MB. PYTHON needs numpy and scipy for the operator test only.
PY=${1:-python3}; CXX=${2:-c++}; H=$(cd "$(dirname "$0")" && pwd); O=${3:-$H/out}; mkdir -p "$O" || exit 1; O=$(cd "$O" && pwd); cd "$O" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
bad() { echo "RESULT FAILED: $1"; exit 1; }
for p in a b c; do $CXX -O3 -std=c++17 -o minima_$p "$H/minima_$p.cpp" 2> compile_$p.log || bad "compiler, program $p"; done
$PY "$H/make_points.py" > points.txt || bad "corner points"; cmp -s points.txt "$H/points.txt" || bad "corner points differ from points.txt"
for n in 1 2 3; do ./minima_a $n < points.txt > a_$n.0.log && ./minima_b $n 0.05 < points.txt > b_$n.0.log && ./minima_c $n 0 1 < points.txt > c_$n.0.log || bad "minima, $n holes"; done
./minima_a 4 < points.txt > a_4.0.log || bad "program A, 4 holes"
for q in 0 1 2 3; do ./minima_b 4 0.05 $q 4 < points.txt > b_4.$q.log && ./minima_c 4 $q 4 < points.txt > c_4.$q.log || bad "4 holes, part $q"; done
[ "$(grep -h 'failed=0$' b_*.log | wc -l | tr -d ' ')" = 7 ] || bad "reversal test of program B"
echo "passed: minima of B, programs A, B, C"
for p in a b c; do $PY "$H/conditions.py" "$H/trial_states.txt" points.txt "${p}_%d.*.log" > conditions_$p.log 2>&1; [ "$(tail -1 conditions_$p.log)" = "ALL CONDITIONS HOLD" ] || bad "conditions, program $p"; done
echo "passed: all conditions with the numbers of each program alone"
$PY "$H/test_operator.py" points.txt > test_operator.log 2>&1; [ "$(tail -1 test_operator.log)" = "OPERATOR TEST PASSED" ] || bad "operator test"
$PY "$H/test_bound.py" points.txt 20000 > test_bound.log 2>&1; [ "$(tail -1 test_bound.log)" = "BOUND TEST PASSED" ] || bad "test of the minima"
echo "passed: tests with exact fermion signs and random clusters"
# controls: each must be refused
awk '{ $4=$4*1.03; $3=$3*0.98; print }' points.txt > damaged_points.txt
for p in a b c; do case $p in b) ./minima_b 2 0.05 < damaged_points.txt > control_$p.0.log;; *) ./minima_$p 2 0 1 < damaged_points.txt > control_$p.0.log;; esac
  grep 'J=9' control_$p.0.log | grep -q -- '-0\.[1-9]' || bad "control 1 not refused by program $p"; done
if $PY "$H/conditions.py" "$H/trial_states.txt" damaged_points.txt 'c_%d.*.log' > control_star.log 2>&1; then bad "control 2 not refused"; fi; grep -q 'assert l>=2/us+2/ut' control_star.log || bad "control 2 refused for another reason"
sed 's/^\(.*| \)\(-\{0,1\}\)\([0-9]*\)$/\1\3/' "$H/trial_states.txt" > damaged_states.txt; cmp -s damaged_states.txt "$H/trial_states.txt" && bad "control 3 changes nothing"
if $PY "$H/conditions.py" damaged_states.txt points.txt 'c_%d.*.log' > control_trial.log 2>&1; then bad "control 3 not refused"; fi; grep -q 'sums agrees: False' control_trial.log || bad "control 3 refused for another reason"
mkdir -p weak; for f in c_*.log; do awk '{ if (match($0,/min B = [-0-9.]+/)) $0=substr($0,1,RSTART+7) sprintf("%.6f",substr($0,RSTART+8,RLENGTH-8)/10) substr($0,RSTART+RLENGTH); print }' $f > weak/$f; done; cmp -s weak/c_1.0.log c_1.0.log && bad "control 4 changes nothing"
$PY "$H/conditions.py" "$H/trial_states.txt" points.txt 'weak/c_%d.*.log' > control_weak.log 2>&1; [ "$(tail -1 control_weak.log)" = "NOT ALL" ] || bad "control 4 not refused"
echo "refused as they must be: 4 controls"
echo "RESULT ALL PASSED"
