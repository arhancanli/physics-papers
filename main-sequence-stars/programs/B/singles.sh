#!/bin/sh
# program B: the stars at the masses of points.txt, one by one (box 1e-8 in the four numbers, matching at r=0.3 R_sun).  singles.sh BINARY-FOLDER
P=${1:-.}; n=0; ok=0; T=$P/one.$$
while read m a b c d; do n=$((n+1)); $P/star 0.70 0.02 $m $a $b $c $d -n 2 -r 1e-8 -x 0.3 > $T 2>&1; r=$(tail -1 $T); echo "M=$m $(grep '^u ' $T | tail -1) | $r"; case "$r" in "RESULT True"*) ok=$((ok+1));; esac; done < points.txt
rm -f $T; echo "RESULT $([ $n = $ok ] && echo True || echo False) singles $ok of $n"
