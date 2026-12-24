#!/bin/sh
# Checks the computer part of the paper.   usage:  PY=python3 CXX=c++ sh verify_all.sh PIECE...
#   sums     exact sums of the trial states, two programs, with a damaged state as control
#   a        lower bounds for two holes, program A, with two controls
#   c        lower bounds for two holes, program C, with one control
#   tests    sign rule against ordinary fermions, the lemma on random sets, the count of Section 1.4, small tori
#   decide   Theorem A from the output of the pieces above, with two controls
#   all      sums a c tests decide (this is a complete check with two programs for every step)
#   b        lower bounds for two holes, program B (Python, exact test of the block; slower, more memory), and Theorem A from them; needs sums;
#            the same in parts: b_high b_mid b_low b_decide
#   logs     no computation of bounds: checks that the logs in logs/ are complete and decides Theorem A from them
# Exit status 0 and the last line PASSED only if every step gives the stated result. Python 3.10 with numpy and scipy is needed for every piece, a C++17
# compiler with LAPACK (macOS: Accelerate; elsewhere -llapack, or set LAPACK) for all but logs and b. Output goes to out/ ; see README.md for times and memory.
cd "$(dirname "$0")" || exit 1
PY="${PY:-python3}"; CXX="${CXX:-c++}"; st=0
if [ -z "$LAPACK" ]; then if [ "$(uname)" = Darwin ]; then LAPACK="-framework Accelerate"; else LAPACK="-llapack"; fi; fi
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
[ $# -gt 0 ] || { sed -n '2,14p' "$0"; exit 1; }
[ "$("$PY" -c 'import sys, numpy, scipy.sparse.linalg; print("ready" if sys.version_info >= (3, 10) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.10 or newer with numpy and scipy does not start: $PY"; echo "FAILED"; exit 1; }
mkdir -p out || exit 1
say() { echo "$1"; case "$1" in FAILED*) st=1;; esac; }
make() { "$CXX" -O3 -std=c++17 $3 -o "out/$1" "$1.cpp" $2 2> "out/$1.compile" || { echo "the compiler $CXX does not translate $1.cpp, see out/$1.compile"; echo "FAILED"; exit 1; }; }
# step NAME LAST-LINE COMMAND...   status 0 and this last line
step() { n="$1"; want="$2"; shift 2; t0=$(date +%s); "$@" > "out/$n.log" 2>&1; s=$?; t1=$(date +%s)
  if [ $s -eq 0 ] && [ "$(tail -1 "out/$n.log")" = "$want" ] && ! grep -q 'Traceback\|Warning\|STOP' "out/$n.log"; then say "passed   $n  $((t1-t0)) s"; else say "FAILED   $n (status $s)"; fi; }
# refuse NAME PATTERN COMMAND...   status 2, PATTERN in the output, last line RESULT False
refuse() { n="$1"; pat="$2"; shift 2; "$@" > "out/$n.log" 2>&1; s=$?
  if [ $s -eq 2 ] && grep -q "$pat" "out/$n.log" && [ "$(tail -1 "out/$n.log")" = "RESULT False" ]; then say "refused  $n"; else say "FAILED   $n: control not refused (status $s)"; fi; }
# proved DIR NUMBER LOG...   the logs together contain this number of proved bounds and nothing that is not proved
proved() { d="$1"; k="$2"; shift 2; m=0; for f in "$@"; do [ -f "$d/$f.log" ] || { say "FAILED   $d/$f.log is missing"; return; }
    [ "$(tail -1 "$d/$f.log")" = "RESULT True" ] || { say "FAILED   $d/$f.log is not complete"; return; }; ! grep -q 'NOT PROVED' "$d/$f.log" || { say "FAILED   $d/$f.log"; return; }; m=$((m+$(grep -c ' PROVED' "$d/$f.log"))); done
  if [ $m -eq "$k" ]; then say "passed   $k bounds in $*"; else say "FAILED   $m bounds instead of $k in $*"; fi; }
short() { grep '^CHECK' "$1" | sed 's/ inconsistent 0 hops [0-9]*//'; }
A="a_big a_mid a_high a_top"; B="b_low b_mid b_high"; C="c_big c_mid c_high c_top"
theorem() { d="$1"; short "$d/sums_a.log" > out/sums_a.txt; short "$d/sums_b.log" > out/sums_b.txt
  if [ "$(wc -l < logs/sums.txt | tr -d ' ')" = 13 ] && cmp -s out/sums_a.txt logs/sums.txt && cmp -s out/sums_b.txt logs/sums.txt; then say "passed   the sums of 13 trial states agree"; else say "FAILED   sums differ"; fi
  proved "$d" 19 $A; proved "$d" 19 $C
  step decide_a "RESULT True" "$PY" decide_a.py "$d/sums_a.log" $(for f in $A; do echo "$d/$f.log"; done)
  step decide_b "RESULT True" "$PY" decide_b.py "$d/sums_b.log" $(for f in $C; do echo "$d/$f.log"; done)
  grep '^TABLE\|^LOWER' out/decide_a.log > out/table_a.txt; if cmp -s out/table_a.txt logs/table_a.txt; then say "passed   Tables 1 and 2 of the paper"; else say "FAILED   tables differ from logs/table_a.txt"; fi
  step check_paper "RESULT True" "$PY" check_paper.py out/decide_a.log out/decide_b.log "$d"
  refuse control_missing "MISSING BOUND" "$PY" decide_a.py "$d/sums_a.log" $(for f in $A; do echo "$d/$f.log"; done) drop=2:-1
  refuse control_lower "margin not positive" "$PY" decide_a.py "$d/sums_a.log" $(for f in $A; do echo "$d/$f.log"; done) lower=0.03; }
theorem_b() { d="$1"; proved "$d" 19 $B; step decide_with_b "RESULT True" "$PY" decide_a.py "$d/sums_a.log" $(for f in $B; do echo "$d/$f.log"; done); }
piece() { case "$1" in
  sums) make sums_b "" ""; rm -rf out/states; mkdir -p out/states out/damaged; "$PY" -c 'import gzip,glob,os
for f in sorted(glob.glob("states/*.gz")): open("out/states/"+os.path.basename(f)[:-3],"wb").write(gzip.open(f).read())
l=open("out/states/four_13_1.txt").read().split("\n"); l[4]=("" if l[4][0]=="-" else "-")+l[4].lstrip("-"); open("out/damaged/four_13_1.txt","w").write("\n".join(l))' || { say "FAILED   states cannot be read"; return; }
    step sums_a "RESULT done" "$PY" sums_a.py out/states/*.txt; step sums_b "RESULT done" out/sums_b out/states/*.txt
    step control_damaged_state "RESULT done" "$PY" sums_a.py out/damaged/four_13_1.txt; bad="$(short out/control_damaged_state.log)"; good="$(grep ' four_13_1.txt ' logs/sums.txt)"
    if [ -n "$bad" ] && [ -n "$good" ] && [ "$bad" != "$good" ]; then say "refused  control_damaged_state"; else say "FAILED   a damaged state is not noticed"; fi;;
  a) make bound_a "$LAPACK" ""
    step a_big "RESULT True" out/bound_a 4 7 32 3 7 8 1 v900:1:43000 v1000:1:40200 v1000:-1:40000
    step a_mid "RESULT True" out/bound_a 4 7 32 3 6 7 1 v1250:1:37300 v1250:-1:35350 v1500:1:35520 v1500:-1:32520 v2000:1:33120 v2000:-1:27950 v3000:1:31780 v3000:-1:21800
    step a_high "RESULT True" out/bound_a 4 6 32 3 5 6 1 v4000:1:33130 v4000:-1:17600 v6000:1:39000 v6000:-1:12660
    step a_top "RESULT True" out/bound_a 3 5 32 2 4 5 0 v9000:1:51300 v9000:-1:9100 v13000:1:69500 v13000:-1:6600
    refuse control_a_false "table 0 next 0 rest 0 high 0 sign 0; corners 128 failed 128" out/bound_a 4 6 32 3 5 6 1 v2000:1:32700
    refuse control_a_damaged "rows failed: table [1-9]" out/bound_a 4 6 32 3 5 6 1 x2000:1:33120;;
  b) for q in b_high b_mid b_low b_decide; do piece $q; done;;
  b_high) step b_high "RESULT True" "$PY" bound_b.py 3,2,2,3,4,0 4000:1:33500 4000:-1:18500 6000:1:39300 6000:-1:13300 9000:1:51500 9000:-1:9300 13000:1:69600 13000:-1:6700
    refuse control_b_false "NOT PROVED" "$PY" bound_b.py 3,2,2,3,4,0 2000:1:32700;;
  b_mid) step b_mid "RESULT True" "$PY" bound_b.py 3,2,3,6,7,1 1000:1:41500 1250:1:38000 1250:-1:36400 1500:1:35700 1500:-1:33300 2000:1:33250 2000:-1:28400 3000:1:31950 3000:-1:22200;;
  b_low) step b_low "RESULT True" "$PY" bound_b.py 3,2,3,6,8,1 1000:-1:40230 900:1:43200;;
  b_decide) theorem_b out;;
  c) make bound_c "$LAPACK" ""
    step c_big "RESULT True" out/bound_c 4 3 3 7 8 1 32 3 0.9:1:-4.30 1:1:-4.02 1:-1:-4.0
    step c_mid "RESULT True" out/bound_c 4 3 3 6 7 1 40 21 1.25:1:-3.73 1.25:-1:-3.535 1.5:1:-3.552 1.5:-1:-3.252
    step c_high "RESULT True" out/bound_c 5 3 2 6 7 1 40 11 2:1:-3.312 2:-1:-2.795 3:1:-3.178 3:-1:-2.18
    step c_top "RESULT True" out/bound_c 5 3 1 5 6 1 40 12 4:1:-3.313 4:-1:-1.76 6:1:-3.9 6:-1:-1.266 9:1:-5.13 9:-1:-0.91 13:1:-6.95 13:-1:-0.66
    refuse control_c_false "corners 200 failed [1-9]" out/bound_c 5 3 2 6 7 1 40 11 2:1:-3.27;;
  tests) make test_tori "" ""; step test_signs "RESULT True" "$PY" test_signs.py; step second_order "RESULT True" "$PY" second_order.py
    for q in "1 8" "2 7" "3 7" "4 6"; do set -- $q; step "test_tori_$1" "RESULT done" out/test_tori 16 $1 $2 240 2:1 0.9:1 1:-1; done;;
  decide) theorem out;;
  logs) for f in control_a_false control_a_damaged control_b_false control_c_false; do [ "$(tail -1 logs/$f.log)" = "RESULT False" ] || say "FAILED   logs/$f.log"; done; theorem logs; theorem_b logs;;
  *) say "FAILED   unknown piece $1";; esac; }
for p in "$@"; do if [ "$p" = all ]; then for q in sums a c tests decide; do piece $q; done; else piece "$p"; fi; done
if [ $st -eq 0 ]; then echo "PASSED"; else echo "FAILED"; fi
exit $st
