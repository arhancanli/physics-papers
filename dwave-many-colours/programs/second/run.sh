#!/bin/sh
# run.sh OUT PART : PART = a (J/t = .3), b (J/t = .4), c (controls and point values). Needs c++, python3 (numpy for sample.py). Below 20 MB (sample.py 150 MB), one thread.
cd "$(dirname "$0")"; O=$1; mkdir -p "$O"; PY=${PY:-python3}; c++ -std=c++17 -O2 -ffp-contract=off -o "$O/boxes_$2" boxes.cpp || exit 1; X="$O/boxes_$2"
A3="0.3 0.174 0.346"; A4="0.4 0.25 0.333"
tr(){ $X face $1 $2 $3 1.6 0 1 > "$O/$4_face.txt"; p=0; while [ $p -lt 32 ]; do $X tree $1 $2 $3 1.6 $p 32 60000 > "$O/$4_$p.txt"; echo "$4 $p $(tail -1 "$O/$4_$p.txt")"; p=$((p+1)); done
  $PY -I check.py $1 $2 $3 "$O"/$4_*.txt; $PY -I sample.py 60 "$O"/$4_*.txt; }
case $2 in a) tr $A3 a;; b) tr $A4 b;;
c) echo "# point values, floating point solution of the two equations"
 for a in "0.3 .19 .02" "0.3 .19 .045 .46 .06" "0.3 .20 0" "0.3 .20 .03 .5 .12" "0.3 .22 .01" "0.3 .25 0 .6 .07" "0.3 .28 .015 .67 .03" "0.3 .32 0 .79 .016" "0.4 .28 0 .71 .1" "0.4 .30 .02 .75 .066" "0.4 .32 .005 .8 .05"; do $X solve $a; done
 echo "# outside: M < 0 at temperature 0"; for a in "0.3 .15 0 .42 .2" "0.4 .24 0 .63 .15" "0.4 .35 0 .89 .03"; do $X solve $a; done
 echo "# controls that must fail (STOP)"
 $X tree 0.3 .15 .152 1.6 8 32 2000 > "$O/c1.txt"; echo "outside .3 .15: $(tail -1 "$O/c1.txt")"; $X tree 0.4 .24 .242 1.6 12 32 2000 > "$O/c2.txt"; echo "outside .4 .24: $(tail -1 "$O/c2.txt")"
 DAMAGE=1 $X tree 0.3 .19 .20 1.6 9 32 2000 > "$O/c3.txt"; echo "weight damaged: $(tail -1 "$O/c3.txt")"
 $X tree 0.3 .19 .20 1.6 9 32 2000 > "$O/c4.txt"; echo "the same, not damaged: $(tail -1 "$O/c4.txt")"; $PY -I sample.py 30 "$O/c4.txt"
 DAMAGE=2 $X tree 0.3 .19 .20 1.6 9 32 2000 > "$O/c5.txt"; echo "second-order term left out: $(tail -1 "$O/c5.txt")"; echo "must FAIL: $($PY -I sample.py 30 "$O/c5.txt")";;
esac
echo "DONE $2"
