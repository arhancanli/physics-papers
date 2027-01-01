#!/bin/sh
# doubles.sh short : compile doubles.c and compare with the exact values of nodes.py on 8 and 9 sites. doubles.sh full : the table of the paper (about two minutes).
command -v "${CC:-cc}" >/dev/null 2>&1 || { echo "no C compiler, Monte Carlo check skipped"; exit 0; }
t=$(mktemp -d); trap 'rm -f "$t/d"; rmdir "$t"' EXIT; "${CC:-cc}" -O3 doubles.c -o "$t/d" -lm || exit 1; d="$t/d"; bad=0
one() { r=$("$d" $1 $2 $3 $4 -.3 -.9 2); echo "$r"; echo "$r $5" | sed 's/.*: D=//' | awk '{x=($1-$NF)/$3; if(x<0)x=-x; printf "   exact %s, distance %.1f standard errors\n",$NF,x; exit !(x<5)}' || bad=1; }
one 4 2 2 .4 0.080690; one 4 2 3 .4 0.290334; one 4 2 4 .4 0.500000; one 3 3 3 .1 0.161091; one 3 3 4 .1 0.846549
if [ "$1" = full ]; then
  for p in "6 16 14 13" "8 29 26 22" "10 45 40 35" "12 65 58 50" "14 88 78 69"; do set -- $p; for k in $2 $3 $4; do "$d" $1 $1 $k .4 -.3 -.9 5; done; done
  echo "half filling"; for L in 4 6 8 10 12; do "$d" $L $L $((L*L/2)) .4 -.3 -.9 4; done
fi
[ $bad -eq 0 ] && echo "Monte Carlo agrees with the exact values"; exit $bad
