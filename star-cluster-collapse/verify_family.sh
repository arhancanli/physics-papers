#!/bin/sh
# Repeats the computations for the whole family 0 <= n <= 4 in small independent parts; it can be interrupted and started again.
# usage: sh verify_family.sh [python] [part ...]     default parts: p2 glue ends compare controls p1_points p1_sample   (about 45 minutes, below 500 MB)
#   p2         program 2, 100 pieces of about 12 s, compared with logs/family_program2.txt
#   glue       joins the 100 pieces (continuity, slope)      compare    the two programs against each other
#   ends       the ends of the branch are the solutions of Theorem 3.1 found by program 2 (and one control)
#   controls   deliberately wrong input to program 2         p1_sample  family program, every 50th interval of n, compared with the log
#   p1_points  family program at n = 1, 2, 3 with the small block (Table 3)
#   p1_all     family program, all 1000 intervals (2 to 5 hours)
# A part that was killed from outside (exit status 137) is started again, at most five times.  A crash or a missing file is an ERROR.
cd "$(dirname "$0")" || exit 1
PY=${1:-python3}; [ $# -gt 0 ] && shift
CXX=${CXX:-c++}; W=work/family; mkdir -p $W
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
S=program2/start_family.txt; bad=0
run() { # run log command...
  l=$1; shift; try=0
  while :; do "$@" > $W/$l.log 2> $W/$l.err; st=$?; [ $st -eq 137 ] && [ $try -lt 5 ] && { try=$((try + 1)); echo "$l: killed from outside, started again"; sleep 20; continue; }; break; done
  return $st
}
verdict() { [ "$2" = PASS ] || bad=1; echo "$2 $1"; }
for p in ${*:-p2 glue ends compare controls p1_points p1_sample}; do case $p in
  p2) j=0; same=0; ok=0
    while [ $j -lt 100 ]; do
      grep -q '^RESULT pieces .* ok=True$' $W/p2_$j.log 2>/dev/null || run p2_$j $PY program2/collapse_family.py piece $S $j
      grep -q '^PIECE {"ok": true' $W/p2_$j.log && grep -q '^RESULT pieces .* ok=True$' $W/p2_$j.log && ok=$((ok + 1))
      l=$(grep '^PIECE' $W/p2_$j.log); [ -n "$l" ] && grep -qxF -- "$l" logs/family_program2.txt && same=$((same + 1))
      j=$((j + 1))
    done
    [ $ok -eq 100 ] && verdict "program 2: $ok of 100 pieces, $same lines identical to the reference" PASS || verdict "program 2: $ok of 100 pieces" FAIL;;
  glue) L=logs/family_program2.txt; [ -f $W/p2_99.log ] && { cat $W/p2_[0-9].log $W/p2_[0-9][0-9].log > $W/program2.txt; L=$W/program2.txt; }
    run glue $PY program2/collapse_family.py glue $S $W/alpha_table.txt $L && grep -q '^RESULT glue ok=True$' $W/glue.log && verdict "glue ($L)" PASS || verdict glue FAIL;;
  ends) for n in 0 4; do run ends_n$n $PY checks/ends_check.py . $n && grep -q "^RESULT ends n=$n ok=True\$" $W/ends_n$n.log && verdict "ends of the branch, n=$n" PASS || verdict "ends of the branch, n=$n" FAIL; done
    run ends_control $PY checks/ends_check.py . 0 control
    grep -q '^RESULT ends n=0 control ok=False$' $W/ends_control.log && grep -q '^ENDS one-shot proof n=0 passed: True$' $W/ends_control.log && grep -q '^ENDS parameters .* False$' $W/ends_control.log && verdict "control of the ends: refused" PASS || verdict "control of the ends" FAIL;;
  compare) run compare $PY checks/family_compare.py $S logs/family_program1.txt logs/family_program2.txt && grep -q '^RESULT family_compare ok=True$' $W/compare.log && verdict compare PASS || verdict compare FAIL;;
  controls) for j in 0 50 99; do for k in heat_sign neighbour shift=1e-9 shift=0.001 small_block; do
      run control_${j}_$k $PY program2/collapse_family.py control $S $j $k
      if ! grep -q '^RESULT' $W/control_${j}_$k.log; then verdict "control $k, piece $j" ERROR
      elif [ $st -eq 0 ] && grep -q '^RESULT control .* ok=False expected_refusal=True' $W/control_${j}_$k.log; then verdict "control $k, piece $j: refused for the expected reason" PASS
      else verdict "control $k, piece $j" FAIL; fi; done; done;;
  p1_points) [ -x $W/family ] || $CXX -O2 -std=c++17 -ffp-contract=off -w -o $W/family program1/collapse_family_krawczyk.cpp || { verdict "$p: compiler" ERROR; continue; }
    for n in 1 2 3; do run family_n$n $W/family $n:$n program1/family_start/g$((2 * n - 1)).txt 3e-10 3e-3 8
      grep -q '^RESULT .* ok=1 ' $W/family_n$n.log && grep -q '^LOC r=3e-10 ' $W/family_n$n.log && verdict "family program, n=$n: $(cmp -s $W/family_n$n.log logs/family_n$n.log && echo identical to the reference || echo differs from the reference)" PASS || verdict "family program, n=$n" FAIL; done;;
  p1_sample|p1_all) [ $p = p1_all ] && step=1 || step=50
    [ -x $W/family ] || $CXX -O2 -std=c++17 -ffp-contract=off -w -o $W/family program1/collapse_family_krawczyk.cpp || { verdict "$p: compiler" ERROR; continue; }
    k=0; ok=0; same=0; tot=0
    while [ $k -lt 1000 ]; do
      f=p1_$k; set -- $(grep "^$k " logs/family_program1.txt | cut -d' ' -f1-3); tot=$((tot + 1))
      grep -q '^RESULT .* ok=1 ' $W/$f.log 2>/dev/null || run $f $W/family $2:$3 program1/family_start/g$((k / 125)).txt 0 3e-3 8
      l="$k $2 $3 $(grep -E '^UNIQ|^RESULT|isolating|cones' $W/$f.log | tr '\n' ' ')"
      grep -q '^RESULT .* ok=1 ' $W/$f.log && ok=$((ok + 1)); grep -qxF -- "$l" logs/family_program1.txt && same=$((same + 1))
      k=$((k + step))
    done
    [ $ok -eq $tot ] && verdict "family program: $ok of $tot intervals, $same lines identical to the reference" PASS || verdict "family program: $ok of $tot intervals" FAIL;;
  *) echo "unknown part $p"; bad=1;;
esac; done
if [ $bad -eq 0 ]; then echo "FAMILY VERIFIED"; else echo "NOT VERIFIED"; exit 1; fi
