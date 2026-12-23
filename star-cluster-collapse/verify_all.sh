#!/bin/sh
# Repeats every computation of the paper in small independent parts.
# usage: sh verify_all.sh [python] [part ...]      without parts: all of them (about 30 minutes on one processor, below 500 MB)
#        sh verify_all.sh python3 p1_n0 p2_n4      only these two
# A part that was killed from outside (exit status 137) is started again, at most five times.
# Verdicts: PASS   a proof part was accepted, or a control part ran on its input and was refused for the reason that it aims at
#           FAIL   the program came to its end with another verdict or another reason
#           ERROR  the program did not come to its end (missing file, crash, killed); this never counts as a refusal
cd "$(dirname "$0")" || exit 1
PY=${1:-python3}; [ $# -gt 0 ] && shift
CXX=${CXX:-c++}
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
W=work; mkdir -p $W
P1="p1_n0 p1_n4 p1_n0_wide p1_n4_wide p1_uniqueness p1_control_entropy p1_control_gravity p1_control_fixedpoint"
P2="p2_n0 p2_n4 p2_n0_control_heat p2_n4_control_heat p2_n0_control_neighbour p2_n4_control_neighbour p2_n0_control_shift p2_n4_control_shift p2_n4_control_smallblock"
PARTS=${*:-model selftest $P1 $P2}
build() { [ -x $W/p1_$1 ] || $CXX -O2 -std=c++17 -ffp-contract=off -DCONTROL=$1 -o $W/p1_$1 program1/collapse_krawczyk.cpp; }
prog1() { build 0 && $W/p1_0 $1 program1/start_n$1.txt $2 $W/box_n$1$3.txt $W/block_n$1$3.txt $W/solution_n$1$3.txt; }
part() {
  case $1 in
    model) $PY checks/model_check.py;;
    selftest) $PY checks/controls_check.py;;
    p1_n0) prog1 0 proof;;
    p1_n4) prog1 4 proof;;
    p1_n0_wide) prog1 0 wide _wide;;
    p1_n4_wide) prog1 4 wide _wide;;
    p1_uniqueness)
      for n in 0 4; do
        [ -f $W/solution_n$n.txt ] || prog1 $n proof > /dev/null || return 1
        [ -f $W/solution_n${n}_wide.txt ] || prog1 $n wide _wide > /dev/null || return 1
      done
      $PY checks/uniqueness_check.py $W;;
    p1_control_entropy) build 1 && $W/p1_1 0 program1/start_n0.txt proof;;
    p1_control_gravity) build 2 && $W/p1_2 0 program1/start_n0.txt proof;;
    p1_control_fixedpoint) build 3 && $W/p1_3 0 program1/start_n0.txt proof;;
    p2_n0) $PY program2/collapse_ball.py proof 0;;
    p2_n4) $PY program2/collapse_ball.py proof 4;;
    p2_n0_control_heat) $PY program2/collapse_ball.py control 0 heat_sign;;
    p2_n4_control_heat) $PY program2/collapse_ball.py control 4 heat_sign;;
    p2_n0_control_neighbour) $PY program2/collapse_ball.py control 0 neighbour;;
    p2_n4_control_neighbour) $PY program2/collapse_ball.py control 4 neighbour;;
    p2_n0_control_shift) $PY program2/collapse_ball.py control 0 shift=1e-10;;
    p2_n4_control_shift) $PY program2/collapse_ball.py control 4 shift=1e-9;;
    p2_n4_control_smallblock) $PY program2/collapse_ball.py control 4 small_block;;
    *) echo "unknown part $1"; return 2;;
  esac
}
# judge part status: prints PASS, FAIL or ERROR.  has/hasnot: a line of the log matches / no line matches
has() { grep -Eq -- "$1" $W/$p.log; }
hasnot() { ! has "$1"; }
judge() {
  has '^RESULT' && ! grep -q Traceback $W/$p.err || { echo ERROR; return; }
  case $p in
    p1_control_*) [ $st -eq 4 ] && has '^RESULT program1 .* ok=0 ' && has 'field consistency 0' && hasnot 'field consistency 1' &&
      hasnot FAILED && has '^monotone 1' && case $p in *fixedpoint) hasnot 'isolating 0';; *) has 'isolating 0';; esac;;
    p2_*control*) [ $st -eq 0 ] && has '^RESULT program2 control .* ok=False expected_refusal=True' && case $p in
        *heat) has '^ centre, c<0: lower bounds' && has 'shot refused: orbit left before';;
        *neighbour) has 'covering False$' && has ': isolating True' && has '^ convergence True' && has 'positivity.* True$' && has 'all orbits of the square have';;
        *smallblock) has 'covering True$' && has ': isolating False' && has '^ convergence True' && has 'positivity.* True$';;
        *shift) has '^ bending 0' && has 'stopped: (tail bound failed|orbit left before)';;
      esac;;
    p1_n*) [ $st -eq 0 ] && has '^RESULT program1 .* ok=1 ';;
    p2_n*) [ $st -eq 0 ] && has '^RESULT program2 proof .* ok=True unique=True ';;
    *) [ $st -eq 0 ] && has '^RESULT .* ok=True$';;
  esac && echo PASS || echo FAIL
}
bad=0
for p in $PARTS; do
  try=0
  while :; do
    part $p > $W/$p.log 2> $W/$p.err; st=$?
    [ $st -eq 137 ] && [ $try -lt 5 ] && { try=$((try + 1)); echo "$p: killed from outside, started again ($try)"; sleep 20; continue; }
    break
  done
  v=$(judge)
  [ $v = PASS ] || bad=1
  if [ ! -f logs/$p.log ]; then same="no reference log for this part"; elif cmp -s $W/$p.log logs/$p.log; then same="log identical to the reference"; else same="log differs from the reference (exit status $st)"; fi
  echo "$v $p: $same"
done
if [ $bad -eq 0 ]; then echo "ALL VERIFIED"; else echo "NOT VERIFIED"; exit 1; fi
