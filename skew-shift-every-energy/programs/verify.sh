#!/bin/bash
# bash verify.sh PYTHON OUTFOLDER : the short check (at most 20 minutes, one thread, below 280 MB). Needs a C and a C++ compiler and Python 3.8 or newer without packages.
# It reads the logs of the complete runs, repeats samples with all programs and runs controls that must fail. The complete runs: see README.md.
[ $# -ge 2 ] || { echo "usage: bash verify.sh PYTHON OUTFOLDER"; exit 2; }
PY=$(command -v "$1") || { echo "no python"; exit 2; }; mkdir -p "$2" || exit 2; O=$(cd "$2" && pwd); H=$(cd "$(dirname "$0")" && pwd); cd "$O" || exit 2; rm -f ./*.log
BAD=0; N=0; g=.6180339887498949; T0=$(date +%s); W=".4494897 1e-6 60"
ok() { N=$((N+1)); if [ "$1" -eq 0 ]; then echo "passed: $2 [$(( $(date +%s)-T0 )) s]"; else echo "NOT PASSED: $2"; BAD=$((BAD+1)); fi; }
no() { if [ "$1" -ne 0 ]; then ok 0 "$2"; else ok 1 "$2"; fi; }
U() { "$PY" -I -B "$H/union.py" "$@"; }
C="-O3 -ffp-contract=off"
cc $C -o quad8 "$H/quad8.c" -lm && cc $C -DSMALL -o cone8s "$H/cone8.c" -lm && cc $C -o third "$H/third.c" -lm && c++ -std=c++17 $C -o ref4 "$H/ref4.cpp"; ok $? "four programs compiled"
echo "== the logs of the complete runs"
U first "$H"/logs/first/*.log; ok $? "Theorem 1, program quad8: every energy from 0 to 3.98"
U second "$H"/logs/second/*.log; ok $? "Theorem 1, program ref4: the length given in second_covered.txt"
U zero "$H"/logs/zero/*.log; ok $? "Theorem 2, each number from two programs"
U meet "$H"/logs/first/*.log "$H"/logs/second/*.log "$H"/logs/zero/*.log; ok $? "enclosures of different programs meet"
echo "== samples, computed now"
for s in .08 .21; do ./quad8 E .98 .005 $s 300 1200 .005 1e-6 1e-6 60 .4494897 .25 .12 0; done | tee quad8.log; U part 0 .01 .36 quad8.log; ok $? "quad8, energies 0 to .01"
for s in .52 .62; do ./ref4 .13562 .000620001 $s 400 1600 .06 .98 1e-6 $W; done | tee ref4.log; U part .135 .13624 .005 ref4.log; ok $? "ref4 on the weakest rectangle of quad8"
for s in .08 .21; do ./ref4 .005 .005 $s 200 800 .1 .98 1e-6 $W; done | tee ref4b.log; U part 0 .01 .34 ref4b.log; ok $? "ref4, energies 0 to .01"
for s in .17 .25; do ./ref4 0 0 $s 300 1200 .1 .8 0 $g 1e-9 60; done | tee zero8a.log; U point .8 .2044 zero8a.log; ok $? "ref4, coupling .8, energy 0"
for s in .17 .25; do ./cone8s L .8 0 $s 400 1600 0 0 1e-9 100 $g .3 .1 0; done | tee zero8b.log; U point .8 .2044 zero8b.log; ok $? "cone8, coupling .8, energy 0"
for s in .21 .28; do ./third .7 0 0 0 $g 1e-9 $s 800 3200 60 0 2>/dev/null; done | tee zero7.log; U point .7 .1519 zero7.log; ok $? "third, coupling .7, energy 0"
U meet quad8.log ref4.log ref4b.log zero8a.log zero8b.log zero7.log "$H"/logs/first/q*.log "$H"/logs/zero/*.log > meet.log; ok $? "the new enclosures meet the old ones"
echo "== coupling 0 and energy 3: L = arcosh(3/2) = .9624236501..."
{ ./quad8 E 0 3 .3 40 160 1e-7 0 1e-6 60 .4494897 .25 .12 0; ./cone8s E 0 3 .3 40 160 1e-7 0 1e-6 60 .4494897 .25 .15 0; ./third 0 0 3 1e-7 .4494897 1e-6 .3 40 160 30 0 2>/dev/null; ./ref4 3 1e-7 .3 40 160 .2 0 0 $W; } | tee known.log; U known .9624236501 known.log; ok $? "known value"
echo "== controls: each of these must be refused"
MB=280 ./quad8 E 0 1.5746 .33 300 1200 0 0 1e-9 60 .4494897 .25 .12 0 > /dev/null; no $? "quad8, coupling 0 at an energy of the spectrum (L = 0)"
./ref4 .3 .005 .12 200 800 .1 .95 1e-6 .6180339887 1e-6 60 > /dev/null; no $? "ref4, golden mean, energy .3, a height without separated directions"
./ref4 1.57592 .005 .48 200 800 .2 .98 1e-6 $W > /dev/null; ok $? "(the true case for the next two passes)"
WRONG=1 ./ref4 1.57592 .005 .48 200 800 .2 .98 1e-6 $W > /dev/null; no $? "ref4 with a wrong sign in the matrix"
DAMAGE=1 ./ref4 1.57592 .005 .48 200 800 .2 .98 1e-6 $W > /dev/null; no $? "ref4 with halved radii"
DAMAGE=1 ./cone8s L .8 0 .25 400 1600 0 0 1e-9 100 $g .3 .1 0 > /dev/null; no $? "cone8 with halved radii"
cat "$H"/logs/first/*.log > all.log; grep -v " E=0.13562 " all.log > hole.log; U first hole.log > /dev/null; no $? "logs with one rectangle removed"
sed 's/^\(RESULT8 E lam=0.98 E=0.13562 .*\)other+-1e-06/\1other+-1e-07/' all.log > narrow.log; U first narrow.log > /dev/null; no $? "logs with one rectangle for a smaller set of couplings"
sed 's/^\(RESULT8 E lam=0.98 E=0.13562 .*\): PASS/\1: FAIL/' all.log > fail.log; U first fail.log > /dev/null; no $? "logs with one refused rectangle"
sed 's/^\(RESULT8 E lam=0.98 E=0.13562 .* s=0.62 .*\)upper 0.6000392/\1upper 0.6010392/' all.log > weak.log; U first weak.log > /dev/null; no $? "logs with one larger upper bound"
rm -f all.log hole.log narrow.log fail.log weak.log
echo "$((N-BAD)) of $N passed, $(( $(date +%s)-T0 )) s"; if [ "$BAD" -eq 0 ]; then echo "RESULT ALL PASSED"; else echo "RESULT $BAD NOT PASSED"; exit 1; fi
