#!/bin/sh
# Checks the computer part of the paper.   usage:  PY=python3 CXX=c++ sh verify_all.sh PIECE...
#   inputs   compares the bounds and sums taken from the two earlier papers with their folders, if these lie next to this one (../../two-holes-binding, ../../hole-pairs-attract)
#   sums     exact sums of the trial states with three holes, two programs, with a damaged state as control
#   b        lower bounds for three holes, program B (finds and decides), with one control; writes the functions to out/functions
#   c        the functions written by program B, verified by program C, with a self-test and two controls; needs b   (parts: c_low c_high c_controls)
#   a        lower bounds for three holes, program A (finds and decides its own functions), with one control   (parts: a_low a_high)
#   tests    tests that are not part of a proof: ordinary spins on the 64x64 torus, exact diagonalisation for Part I and on the 4x4 torus; needs b
#   decide   Theorems 3, 4 and 6 and the tables of the paper from the output of the pieces above, with two controls
#   all      inputs sums b c a tests decide (every step of the proof with at least two programs)
#   logs     computes no bound: checks that the stored logs of complete runs are complete and decides the theorems from them
# Exit status 0 and the last line PASSED only if every step gives the stated result. Python 3.10 or newer with numpy is needed for every piece, a C++17 compiler for sums, b, a and tests.
# Output goes to out/ ; see README.md for times and memory.
cd "$(dirname "$0")" || exit 1
PY="${PY:-python3}"; CXX="${CXX:-c++}"; st=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
[ $# -gt 0 ] || { sed -n '2,15p' "$0"; exit 1; }
[ "$("$PY" -c 'import sys, numpy; print("ready" if sys.version_info >= (3, 10) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.10 or newer with numpy does not start: $PY"; echo "FAILED"; exit 1; }
mkdir -p out/functions out/states || exit 1
say() { echo "$1"; case "$1" in FAILED*) st=1;; esac; }
make() { "$CXX" -O3 -std=c++17 -o "out/$1" "$1.cpp" 2> "out/$1.compile" || { echo "the compiler $CXX does not translate $1.cpp, see out/$1.compile"; echo "FAILED"; exit 1; }; }
# step NAME LAST-LINE COMMAND...   status 0 and this last line
step() { n="$1"; want="$2"; shift 2; t0=$(date +%s); "$@" > "out/$n.log" 2>&1; s=$?; t1=$(date +%s)
  if [ $s -eq 0 ] && [ "$(tail -1 "out/$n.log")" = "$want" ] && ! grep -q 'Traceback\|Warning\|STOP\|FAIL ' "out/$n.log"; then say "passed   $n  $((t1-t0)) s"; else say "FAILED   $n (status $s)"; fi; }
# refuse NAME PATTERN COMMAND...   status 2, PATTERN in the output, last line RESULT False
refuse() { n="$1"; pat="$2"; shift 2; "$@" > "out/$n.log" 2>&1; s=$?
  if [ $s -eq 2 ] && grep -q "$pat" "out/$n.log" && [ "$(tail -1 "out/$n.log")" = "RESULT False" ]; then say "refused  $n"; else say "FAILED   $n: control not refused (status $s)"; fi; }
# proved DIR NUMBER LOG...   the logs together contain this number of proved bounds and nothing that is not proved
proved() { d="$1"; k="$2"; shift 2; m=0; for f in "$@"; do [ -f "$d/$f.log" ] || { say "FAILED   $d/$f.log is missing"; return; }
    [ "$(tail -1 "$d/$f.log")" = "RESULT True" ] || { say "FAILED   $d/$f.log is not complete"; return; }; ! grep -q 'NOT PROVED' "$d/$f.log" || { say "FAILED   $d/$f.log"; return; }; m=$((m+$(grep -c ' PROVED' "$d/$f.log"))); done
  if [ $m -eq "$k" ]; then say "passed   $k bounds in $*"; else say "FAILED   $m bounds instead of $k in $*"; fi; }
nums() { grep '^SUMS' "$1" | sed 's/ configurations.* N / N /; s/ | hops.*//'; }
theorems() { d="$1"; nums "$d/sums_a.log" > out/sums_a.txt; nums "$d/sums_b.log" > out/sums_b.txt
  if [ "$(wc -l < logs/sums.txt | tr -d ' ')" = 8 ] && cmp -s out/sums_a.txt logs/sums.txt && cmp -s out/sums_b.txt logs/sums.txt; then say "passed   the sums of 8 trial states agree"; else say "FAILED   sums differ"; fi
  proved "$d" 16 b_low b_high; proved "$d" 16 c_low c_high; proved "$d" 15 a_low a_high
  step decide_a "RESULT True" "$PY" decide_a.py "$d/sums_a.log" "$d/b_low.log" "$d/b_high.log"
  step decide_b "RESULT True" "$PY" decide_b.py "$d/sums_b.log" inputs/four_hole_sums.txt inputs/one_hole.txt inputs/two_holes.txt -- "$d/c_low.log" "$d/c_high.log"
  step decide_with_a "RESULT True" "$PY" decide_a.py "$d/sums_a.log" "$d/a_low.log" "$d/a_high.log"
  if cmp -s out/decide_a.log logs/decide_a.log; then say "passed   decide_a gives the stored numbers"; else say "FAILED   decide_a differs from logs/decide_a.log"; fi
  step check_paper "RESULT True" "$PY" check_paper.py out/decide_a.log out/decide_b.log "$d"
  refuse control_missing "MISSING BOUND" "$PY" decide_a.py "$d/sums_a.log" "$d/b_low.log" "$d/b_high.log" without=3:1
  refuse control_lower "margin not positive" "$PY" decide_a.py "$d/sums_a.log" "$d/b_low.log" "$d/b_high.log" lower=0.04; }
F=out/functions
piece() { case "$1" in
  inputs) step inputs "RESULT True" "$PY" check_inputs.py ../..;;
  sums) make sums_b; mkdir -p out/damaged; "$PY" -c 'import gzip,glob,os
for f in sorted(glob.glob("states/*.gz")): open("out/states/"+os.path.basename(f)[:-3],"wb").write(gzip.open(f).read())
l=open("out/states/three_9_1.txt").read().split("\n"); l[4]=("" if l[4][0]=="-" else "-")+l[4].lstrip("-"); open("out/damaged/three_9_1.txt","w").write("\n".join(l))' || { say "FAILED   states cannot be read"; return; }
    step sums_a "RESULT done" "$PY" sums_a.py out/states/three_*.txt; step sums_b "RESULT done" out/sums_b out/states/three_*.txt
    step control_damaged_state "RESULT done" "$PY" sums_a.py out/damaged/three_9_1.txt; bad="$(nums out/control_damaged_state.log)"; good="$(grep ' three_9_1.txt ' logs/sums.txt)"
    if [ -n "$bad" ] && [ -n "$good" ] && [ "$bad" != "$good" ]; then say "refused  control_damaged_state"; else say "FAILED   a damaged state is not noticed"; fi;;
  b) make bound_b; rm -f "${F:?}"/phi_*.txt
    step b_low "RESULT True" env OUTDIR=$F out/bound_b 8 0.5 1650:1:32900 1700:1:37000 2000:1:59300 2000:0:2000 2500:1:90000
    step b_high "RESULT True" env OUTDIR=$F out/bound_b 6 0.5 2500:0:22500 3000:1:119000 3000:0:39500 4000:1:176000 4000:0:71000 6000:1:282500 6000:0:128500 9000:1:438500 9000:0:211000 13000:1:642000 13000:0:315000
    refuse control_b_false "no positive solution" out/bound_b 6 0.5 3000:1:125000
    same=1; for f in functions/phi_*.txt; do cmp -s "$f" "out/$f" || same=0; done; echo "note     the functions are $([ $same = 1 ] && echo identical to || echo different from) the stored ones (another compiler may give other integers; program C decides)";;
  c) for q in c_low c_high c_controls; do piece $q; done;;
  c_low) step c_low "RESULT True" "$PY" check_c.py $F/phi_1650_1.txt $F/phi_1700_1.txt $F/phi_2000_1.txt $F/phi_2000_0.txt $F/phi_2500_1.txt;;
  c_high) step c_high "RESULT True" "$PY" check_c.py selftest $(for q in 2500_0 3000_1 3000_0 4000_1 4000_0 6000_1 6000_0 9000_1 9000_0 13000_1 13000_0; do echo $F/phi_$q.txt; done);;
  c_controls) refuse control_c_false "NOT PROVED" "$PY" check_c.py $F/phi_3000_1.txt claim=12.5; refuse control_c_damaged "'near'" "$PY" check_c.py $F/phi_3000_1.txt drop=0;;
  a) make bound_a; for q in a_low a_high; do piece $q; done;;
  a_low) [ -x out/bound_a ] || make bound_a; step a_low "RESULT True" out/bound_a 24 8 0.5 1500000 1700:1:35600 2000:1:56500 2000:0:1500 2500:1:90000;;
  a_high) [ -x out/bound_a ] || make bound_a; step a_high "RESULT True" out/bound_a 24 6 0.5 1500000 2500:0:20500 3000:1:119000 3000:0:39500 4000:1:176000 4000:0:71000 6000:1:282500 6000:0:128500 9000:1:438500 9000:0:211000 13000:1:642000 13000:0:315000
    refuse control_a_false "no positive solution" out/bound_a 24 6 0.5 1500000 3000:1:125000;;
  tests) make test_spins; make test_tori; make test_part1; for q in 1650_1 1700_1 2000_1 2000_0 3000_1 4000_0; do step test_spins_$q "RESULT True" out/test_spins $F/phi_$q.txt 24 15000 11; done
    for q in "8 7" "7 7" "7 6" "6 6"; do set -- $q; step "test_tori_$((16-$1-$2))" "RESULT done" out/test_tori $1 $2 1.7:1 2:1; done; step test_part1 "RESULT True" out/test_part1;;
  decide) theorems out;;
  logs) for f in control_b_false control_c_false control_c_damaged control_a_false; do [ "$(tail -1 logs/$f.log)" = "RESULT False" ] || say "FAILED   logs/$f.log"; done; theorems logs;;
  *) say "FAILED   unknown piece $1";; esac; }
for p in "$@"; do if [ "$p" = all ]; then for q in inputs sums b c a tests decide; do piece $q; done; else piece "$p"; fi; done
if [ $st -eq 0 ]; then echo "PASSED"; else echo "FAILED"; fi
exit $st
