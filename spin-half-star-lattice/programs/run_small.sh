#!/bin/sh
# sh run_small.sh BLOCKS_ONE WALK_TWO FOLDER : the certificates for patches of 13 triangles: condition (C0) for the star lattice; (C) and (C0) for the
# kagome lattice with two additional spins on every bond; and the extremes, floating point. About five minutes, below 100 MB.
B=$1; W=$2; O=$3
for f in - 0 1 2 0,1 0,2 1,2 0,1,2; do for p in 0 2 4 6 8; do "$B" 13 2 0 - $f $p cert 8610 7640 8192 >> "$O/star_open_one.log" || echo "RESULT FAIL" >> "$O/star_open_one.log"; done; "$W" 13 2 0 - $f cert 8610 7640 8192 | grep RESULT >> "$O/star_open_two.log"; done
for f in - 0; do for p in 0 2 4 6 8; do "$B" 13 1 1 n $f $p cert 8226 8160 8192 >> "$O/decorated_one.log" || echo "RESULT FAIL" >> "$O/decorated_one.log"; done; "$W" 13 1 1 n $f cert 8226 8160 8192 | grep RESULT >> "$O/decorated_two.log"; done
for f in - 0 1 2 0,1 0,2 1,2 0,1,2; do for p in 0 2 4 6 8; do "$B" 13 1 1 - $f $p cert 8290 8090 8192 >> "$O/decorated_one.log" || echo "RESULT FAIL" >> "$O/decorated_one.log"; done; "$W" 13 1 1 - $f cert 8290 8090 8192 | grep RESULT >> "$O/decorated_two.log"; done
{ for f in - 0; do for p in 0 2 4 6 8; do "$B" 13 2 0 n $f $p ratio; "$B" 13 1 1 n $f $p ratio; "$B" 13 1 0 n $f $p ratio; done; done; for f in - 0 1 2 0,1 0,2 1,2 0,1,2; do for p in 0 2 4 6 8; do "$B" 13 2 0 - $f $p ratio; "$B" 13 1 1 - $f $p ratio; done; done; } > "$O/extremes_one.log"
{ for f in - 0; do "$W" 13 2 0 n $f ratio 800; "$W" 13 1 1 n $f ratio 800; done; for f in - 0,1,2; do "$W" 13 2 0 - $f ratio 800; done; } | grep RESULT > "$O/extremes_two.log"
{ for x in "tri 2 0" "tri 2 1" "tri 4 0" "hex 1 0" "hex 2 0" "hex 3 0" "hex 4 0" "hex 5 0" "hex 6 0" "hex 7 0" "hex 1 1" "hex 2 1" "hex 3 1" "hex 1 2" "hex 2 2" "hex 1 3"; do "$W" $x - - spectrum; done; } | grep RESULT > "$O/spectra.log"
