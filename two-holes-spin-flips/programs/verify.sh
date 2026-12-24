#!/bin/sh
# usage: sh verify.sh quick|full [python] [C++ compiler]
#   quick (about 5 minutes): both pair programs, all final inequalities and controls, and the row check of 5 of the 33 certificates;
#          the other 28 row checks are READ from ../logs/chain1_rows.log and not repeated.
#   full  (about one hour): everything, with both programs on all 33 certificates.
# Exit status 0 and the last line ALL VERIFIED only if every step gives the stated result. Results go to the new folder out/ .
cd "$(dirname "$0")" || exit 1
MODE="${1:-quick}"; PY="${2:-python3}"; CXX="${3:-c++}"; st=0; C=../certificates
case "$MODE" in quick|full) ;; *) echo "usage: sh verify.sh quick|full [python] [compiler]"; echo "FAILED"; exit 1;; esac
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
[ "$("$PY" -c 'import sys, numpy, scipy.sparse.linalg; print("ready" if sys.version_info >= (3, 9) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.9 or newer with numpy and scipy does not start: $PY"; echo "FAILED"; exit 1; }
[ "$(ls $C/c_*.txt | wc -l | tr -d ' ')" = 33 ] || { echo "not 33 certificates"; echo "FAILED"; exit 1; }
rm -rf out; mkdir out || exit 1
comp() { "$CXX" -O2 -std=c++17 $3 -o "out/$1" "$2" 2> "out/$1.compile" || { echo "the compiler $CXX does not translate $2"; echo "FAILED"; exit 1; }; }
comp rows chain1/rows.cpp "-frounding-math -ffp-contract=off"; comp patterns chain1/patterns.cpp; comp pair chain2/pair.cpp; comp boxes tests/boxes.cpp
good() { if [ "$1" = 0 ]; then echo "passed   $2"; else echo "FAILED   $2"; st=1; fi; }
# step NAME BEGINNING-OF-LAST-LINE COMMAND...
step() { n="$1"; want="$2"; shift 2; "$@" > "out/$n.log" 2>&1; s=$?; case "$(tail -1 "out/$n.log")" in "$want"*) ;; *) s=9;; esac; good $s "$n"; }
# refuse NAME BEGINNING-OF-LAST-LINE COMMAND...   a control: the command must end with status 2
refuse() { n="$1"; want="$2"; shift 2; "$@" > "out/$n.log" 2>&1; s=$?; case "$(tail -1 "out/$n.log")" in "$want"*) ;; *) s=9;; esac; if [ $s = 2 ]; then echo "refused  $n"; else echo "FAILED   $n: control not refused"; st=1; fi; }
step patterns "RESULT patterns 2^24, bonds next to the hole 12, profiles 11294" out/patterns out/patterns.bin
if [ "$MODE" = full ]; then L="$(ls $C/c_*.txt)"; else L="$C/c_0.01_0.5.txt $C/c_0.02_0.52.txt $C/c_0.05_0.68.txt $C/c_0.1_1.15.txt $C/c_0.13_2.0.txt"; fi
: > out/chain1_rows.log; for f in $L; do out/rows "$f" out/patterns.bin >> out/chain1_rows.log 2>&1; good $? "chain1/rows $(basename "$f")"; done
if [ "$MODE" = full ]; then
  : > out/chain2_rows.log; for f in $L; do "$PY" -B chain2/rows.py "$f" >> out/chain2_rows.log 2>&1; good $? "chain2/rows $(basename "$f")"; done; R1=out/chain1_rows.log; R2=out/chain2_rows.log
else R1=../logs/chain1_rows.log; R2=../logs/chain2_rows.log; echo "read     28 row checks of chain 1 and 33 of chain 2 from ../logs (not repeated)"; fi
refuse control_rows_raised "RESULT" out/rows $C/c_0.05_1.0.txt out/patterns.bin 0.003
sed 's/^\([0-9.e+-]*\) 1,0$/0.0100 1,0/' $C/c_0.05_1.0.txt > out/c_damaged.txt; refuse control_rows_damaged "RESULT" out/rows out/c_damaged.txt out/patterns.bin
step chain1_pair "RESULT 27 intervals, K=80, exact arithmetic" "$PY" -B chain1/pair.py check ../data/pair_states.npz out/chain1_pair.txt 80
: > out/chain2_pair.txt
while read -r l a b k; do out/pair 8 $l 0.76 $k $a $b > out/one.log 2>&1 || st=1; grep '^PAIR' out/one.log >> out/chain2_pair.txt; grep '^REST' out/one.log > out/rest; case "$a" in 0.5|0.52|0.68|1.15|2) cat out/rest >> out/chain2_pair.txt;; esac; done < chain2/intervals.txt
[ "$(grep -c '^PAIR' out/chain2_pair.txt)" = 27 ]; good $? "chain2/pair 27 intervals"
step chain1_final "RESULT True" "$PY" chain1/final.py $C $R1 out/chain1_pair.txt
step chain2_final "RESULT True" "$PY" chain1/final.py $C $R2 out/chain2_pair.txt
refuse control_final_lowered "RESULT False" "$PY" chain1/final.py $C $R1 out/chain1_pair.txt lower 0.02
refuse control_final_gap "RESULT False" "$PY" chain1/final.py $C $R1 out/chain1_pair.txt drop c_0.05_0.9.txt
step test_counts "RESULT C 2.3109" "$PY" tests/counts.py
step test_one_hole_upper "RESULT smallest distance" "$PY" tests/one_hole_upper.py 9 $C; grep -q 'violations 0$' out/test_one_hole_upper.log; good $? "no variational energy below a certified bound"
: > out/test_boxes.log; for a in "3 4 1 0.05 0.21806 1 4" "3 4 1.15 0.1 0.49861 1 4" "3 4 0.52 0.02 -1.23346 1 0" "3 4 2 0.13 2.43547 1 4" "4 4 2 0.13 2.43547 0 4"; do out/boxes $a >> out/test_boxes.log 2>&1 || st=1; done
[ "$(grep -c ' ok' out/test_boxes.log)" = 9 ] && ! grep -q 'VIOL\|FAIL\|BAD' out/test_boxes.log; good $? "small boxes, exact diagonalisation"
if [ $st -eq 0 ]; then echo "ALL VERIFIED ($MODE)"; else echo "FAILED"; fi
exit $st
