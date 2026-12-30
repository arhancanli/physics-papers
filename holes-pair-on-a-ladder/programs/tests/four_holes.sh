#!/bin/sh
# exact diagonalisation (floating point) with up to four holes: E(4)+E(0)-2E(2) and E(3)+E(1)-2E(2) on 6 and 8 rungs, open (0) and closed (1)
# usage: c++ -O2 -std=c++17 -o tjed tjed.cpp && sh four_holes.sh     (about ten minutes; not part of the proof)
cd "$(dirname "$0")" || exit 1
f(){ e0=$(./tjed $1 $2 1 1 $3 $4 0 0 200); e1=$(./tjed $1 $2 1 1 $3 $4 1 1 200); e2=$(./tjed $1 $2 1 1 $3 $4 2 0 200); e3=$(./tjed $1 $2 1 1 $3 $4 3 1 200); e4=$(./tjed $1 $2 1 1 $3 $4 4 0 200)
 echo "$e0 $e1 $e2 $e3 $e4" | awk -v n="rungs $1 closed $2 J_leg $3 J_rung $4" '{printf "%s | pair binding %.4f ; E4+E0-2E2 %.4f ; E3+E1-2E2 %.4f\n",n,2*$2-$1-$3,$5+$1-2*$3,$4+$2-2*$3}'; }
for n in 6 8; do for p in 0 1; do f $n $p .4 .8; f $n $p .5 .5; f $n $p .4 .4; done; done
