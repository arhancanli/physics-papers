#!/bin/sh
# sh run_star.sh BLOCKS_ONE WALK_TWO FOLDER : all certificates for the star lattice, both programs. About half an hour on one thread, at most 760 MB.
# Set GUARD to a command that is put in front of every call (for instance nice).
B=$1; W=$2; O=$3
for f in - 3 3,4; do for p in 10 8 6 4 2 0; do $GUARD "$B" 19 2 0 n $f $p cert 8277 8108 8192 >> "$O/star_step_one.log" || echo "RESULT flux $f p $p FAIL" >> "$O/star_step_one.log"; done; done
for f in - 3 3,4; do $GUARD "$W" 19 2 0 n $f cert 8277 8108 8192 >> "$O/star_step_two.log" || echo "RESULT flux $f FAIL" >> "$O/star_step_two.log"; done
