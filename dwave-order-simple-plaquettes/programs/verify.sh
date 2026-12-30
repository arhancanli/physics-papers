#!/bin/sh
# usage: sh verify.sh PYTHON [OUTFOLDER]     runs all programs, the tests, and the controls that must fail; one thread, below 300 MB
# The programs test and compute; they do not verify the proofs in the paper.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); O=${2:-$(mktemp -d)}; mkdir -p "$O"; cd "$HERE" || exit 1; BAD=0; T0=$(date +%s)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
free() { k=0; while ! "$PY" -I -B guard.py > /dev/null 2>&1; do k=$((k+1)); [ $k -gt 720 ] && { echo "RESULT FAILED: the computer stayed busy for two hours"; exit 1; }; sleep 10; done; }
step() { # step NAME PATTERN PROGRAM ARGS : the program must end with code 0 and print a line that matches PATTERN
  n=$1; p=$2; shift 2; free; "$PY" -I -B "$@" > "$O/$n.log" 2>&1; c=$?
  if [ $c -eq 0 ] && grep -Eq "$p" "$O/$n.log"; then echo "ok    $n: $(grep -E "$p" "$O/$n.log" | tail -1 | cut -c1-190)"; else echo "FAIL  $n (exit $c)"; tail -3 "$O/$n.log"; BAD=$((BAD+1)); fi; }
refuse() { # refuse NAME PATTERN PROGRAM ARGS : the program must NOT prove the statement and must say so
  n=$1; p=$2; shift 2; free; "$PY" -I -B "$@" > "$O/$n.log" 2>&1
  if grep -Eq "$p" "$O/$n.log" && ! grep -Eq "OK|ALL POSITIVE|for all U in" "$O/$n.log"; then echo "ok    refused, $n: $(grep -E "$p" "$O/$n.log" | tail -1 | cut -c1-150)"; else echo "FAIL  $n was accepted"; BAD=$((BAD+1)); fi; }
echo "== one square, all U"
step a_p1 "^CERT for all U" square_a.py p1 1/20 4583/1000
step binding_cover1 "ALL POSITIVE" binding.py cover 1/20 4 1/100; step binding_cover2 "ALL POSITIVE" binding.py cover 4 4583/1000 1/1000; step binding_root "sign change certified" binding.py root 4 5
step binding_pts "^RESULT|U=23/5" binding.py pts 1/10 1/2 1 3/2 2 5/2 13/5 3 7/2 4 9/2 229/50 23/5
echo "== two squares, all U: X<0, 0<D<1, pair operator"
step a_parallel "^CERT link parallel" square_a.py cover parallel 1/10 229/50; step a_plane "^CERT link plane" square_a.py cover plane 1/10 13/5
step b_parallel "^RESULT B parallel" square_b.py parallel .1 4.58 .004; step b_plane "^RESULT B plane" square_b.py plane .1 2.6 .004
echo "== tables, links of one strength, designed link"
step a_table "^RESULT TABLE OK" square_a.py table; step b_table_parallel "^RESULT B POINTS" square_b.py parallel .5 4.5 0; step b_table_plane "^RESULT B POINTS" square_b.py plane .5 4.5 0
for u in 0.1 2.6 4.58; do for l in parallel plane; do step b_point_${l}_$u "^RESULT B POINTS" square_b.py $l $u $u 0; done; done; step compare "^RESULT TABLES AGREE" compare.py "$O"
step a_links "^RESULT LINKS OK" square_a.py links; step links_scan "^RESULT SCAN OK" links_scan.py .5 1 1.38 2 3 4 4.58; step a_root "^CERT U=2 " square_a.py root
echo "== the magnet"
step infrared_a_equal "^I\(9/20\)" infrared_a.py equal 300; step infrared_b_equal "^I\(9/20\)" infrared_b.py equal 200
step infrared_a_layers1 "^RESULT LAYERS OK" infrared_a.py layers 300 .25 2.4 1.02; step infrared_a_layers2 "^RESULT LAYERS OK" infrared_a.py layers 640 2.4 3.0625 1.012
step infrared_b_layers1 "^RESULT LAYERS OK" infrared_b.py layers 256 "$O/infrared_a_layers1.log"; step infrared_b_layers2 "^RESULT LAYERS OK" infrared_b.py layers 512 "$O/infrared_a_layers2.log"
echo "== tests (floating point)"
step test_two_squares "^RESULT TWO SQUARES OK" test_two_squares.py 1 2 3; step test_lemma "^120 random graphs" test_lemma.py
echo "== controls that must be refused"
refuse control_a_plane "NOT PROVED near U = 2.634" square_a.py cover plane 13/5 27/10; refuse control_b_plane "NOT PROVED near U = 2.634" square_b.py plane 2.6 2.7 .002
refuse control_a_binding "NOT PROVED \(P1\)" square_a.py p1 9/2 23/5; refuse control_binding "FAILED" binding.py cover 9/2 23/5 1/100
refuse control_layers "NOT PROVED" infrared_a.py layers 160 3.9 4 1.02
sed 's/w=3/w=2/' "$O/infrared_a_layers2.log" > "$O/damaged.log"; refuse control_weights "NOT PROVED" infrared_b.py layers 256 "$O/damaged.log"
grep -v "^j in \[2.6" "$O/infrared_a_layers2.log" > "$O/hole.log"; refuse control_hole "NOT PROVED: no interval" infrared_b.py layers 128 "$O/hole.log"
echo "time: $(( ($(date +%s)-T0)/60 )) minutes"; [ $BAD -eq 0 ] && echo "RESULT ALL PASSED" || { echo "RESULT FAILED: $BAD problems"; exit 1; }
