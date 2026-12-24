#!/bin/sh
# sh programs/verify.sh PYTHON STAGE OUTPUT_FOLDER       run in the main folder of the release
# STAGE = quick (about 10 minutes, 1.5 GB), full (several hours, 10 GB), or the name of one part (see "case" below).
# Needs a C++17 compiler ($CXX, default c++) and Python with the packages of requirements.txt. Ends with ALL VERIFIED or with FAILED and exit code 1.
PY=${1:-python3}; STAGE=${2:-quick}; OUT=${3:-verify-out}; CXX=${CXX:-c++}; P=programs; MEM=${MEMGB:-1.5}
export TRANSFORM_GB=${TRANSFORM_GB:-0.62}
stop() { echo "FAILED: $*"; exit 1; }
[ -f $P/verify.sh ] || stop "start this script in the main folder of the release"
"$PY" -c 'import sys; sys.exit(sys.version_info < (3, 9))' 2>/dev/null || stop "no Python 3.9 or newer: $PY"
"$PY" -c 'import numpy, mpmath, flint' 2>/dev/null || stop "Python packages missing, see $P/requirements.txt"
command -v "$CXX" >/dev/null 2>&1 || stop "no C++ compiler"
mkdir -p "$OUT" || stop "output folder"; O=$(cd "$OUT" && pwd); F="$O/family.bin"
FAMILY=db752a61422d96d9b21436e93c8887e0034ffa7204b4f05477daa850455e4621
BALLS="7.01 5000000000,7.3 5000000000,17.01 100000000,2.71 100000000000,1.01 5000000000"; TOOFAR="7.4 5000000000,18 100000000,3 100000000000"   # km and years: what has to pass (Table 1, and the largest ball), and what has to be refused
WIDE="9500 45000 54000 1.6e-5 3.3e-5"   # allowance of C8 for the motion in the box: km for x1, x2, x1-x2, units for u1, u2
BOXES="94,50,26 76,40,22 58,30,18 44,23,14 20,12,8"    # chain 1, and the wrong families of chain 2
BOXES2="108,58,30 76,40,22 58,30,18 44,23,14 24,14,10" # chain 2: larger in degree 0 and 4, where its method is cruder
says() { grep -q "$2" "$O/$1.log" || { tail -5 "$O/$1.log"; stop "$1: expected '$2'"; }; echo "ok   $1: $(grep "$2" "$O/$1.log" | tail -1 | cut -c1-150)"; }
run() { n=$1; shift; "$@" > "$O/$n.log" 2>&1; }
build() { [ -x "$O/$1" ] || { "$CXX" -std=c++17 -O3 -ffp-contract=off -o "$O/$1.$$" $P/$1.cpp && mv "$O/$1.$$" "$O/$1"; } || stop "compiling $1"; }
sums() { "$PY" - <<'EOF' || stop "checksums"
import hashlib
for line in open('SHA256SUMS'):
    h, name = line.split(None, 1)
    with open(name.strip().lstrip('*'), 'rb') as f:
        s = hashlib.sha256()
        while True:
            b = f.read(1 << 22)
            if not b: break
            s.update(b)
    assert s.hexdigest() == h, name
print('ok   checksums')
EOF
}
unpack() { run unpack "$PY" $P/unpack.py data "$F.$$"; says unpack "RESULT unpack done"; says unpack $FAMILY; mv "$F.$$" "$F"; }
box() { echo $BOXES | cut -d' ' -f$(($1 + 1)); }
degree() { # chain 1: defects of one degree; 4 primes for degree 0, else 3
  build chain1_defects; p=3; e=86; [ $1 = 0 ] && p=4 && e=112; [ $1 = 4 ] && e=84
  run ${3:-degree}$1 "$O/chain1_defects" "${2:-$F}" $1 $(box $1) $p $e $MEM 44,23,14; }
logs() { echo "$1/degree0.log,$1/degree1.log,$1/degree2.log,$1/degree3.log,$1/degree4.log"; }
within() { # the displacements of C10 must be smaller than the allowance used in C8 (ranges1, ranges2)
  awk -v a=$2 -v b=$3 -v c=$4 -v d=$5 -v e=$6 '/^displacement km Jupiter/ { n++; if ($4 < a && $6 < b && $8 < c && $11 < d && $12 < e) k++ } END { exit !(n == 1 && k == 1) }' "$O/$1.log" || stop "$1: displacement larger than the allowance of C8"
  echo "ok   $1: $(grep '^displacement' "$O/$1.log" | cut -c14-), below the allowance of C8"; }
start() { # C12: distance of the printed state of 1 January 2000 from the point of the torus with the angles of data/angles.txt
  run chain1_start "$PY" $P/chain1_start.py "$F" data/start.txt data/angles.txt; run chain2_start "$PY" $P/chain2_start.py data data/start.txt data/angles.txt
  for i in 1 2; do says chain${i}_start "RESULT start chain $i distance"; awk '/^RESULT start/ { if ($6 > 0 && $6 < 0.01) k++ } END { exit !(k == 1) }' "$O/chain${i}_start.log" || stop "the start is not within 0.01 km"; done; }
scale() { # C11 in both chains; the control has rho doubled
  awk '/^#/ { print; next } { printf "%s %s %s %.15f\n", $1, $2, $3, 2 * $4 }' data/scale.txt > "$O/scale_rho.txt"
  for w in "" _rho; do t=data/scale.txt; [ -n "$w" ] && t="$O/scale_rho.txt"; run chain1_scale$w "$PY" $P/chain1_scale.py "$F" "$t"; says chain1_scale$w "RESULT scale chain 1 done"
    run chain2_scale$w "$PY" $P/chain2_scale.py "$F" "$t" "$O/chain2_scale$w.json"; says chain2_scale$w "RESULT scale chain 2 done"; done; }
needscale() { [ -f "$O/chain1_scale.log" ] && [ -f "$O/chain2_scale.json" ] || scale; }
f1() { n=$1; l=$2; a=$3; y=$4; w=$5; shift 5; run $n "$PY" $P/chain1_final.py "$F" $l $a $y $w "$@"; }   # log, logs of chain 1, km, years, scale.txt, chain1_scale.log [json]
f2() { n=$1; shift; run $n "$PY" $P/chain2_final.py "$@"; }
final1() { # folder with the logs of chain 1
  L=$(logs "$1"); S="$O/chain1_scale.log"; needscale
  echo $BALLS | tr ',' '\n' | while read a y; do n=chain1_final_${a}km_$y; f1 $n $L $a $y data/scale.txt "$S" "$O/norms1_$a.json"; says $n "VERDICT PASS"; within $n $WIDE; done || exit 1
  echo $TOOFAR | tr ',' '\n' | while read a y; do n=chain1_final_${a}km_$y; f1 $n $L $a $y data/scale.txt "$S"; says $n "VERDICT FAIL"; done || exit 1
  f1 chain1_final_rho $L 7.01 5000000000 "$O/scale_rho.txt" "$O/chain1_scale_rho.log"; says chain1_final_rho "VERDICT FAIL"
  f2 chain2_final_from_chain1 "$O/norms1_7.01.json" 7.01 5000000000 "$O/chain2_scale.json"; says chain2_final_from_chain1 "VERDICT PASS"
  run test_points_box "$PY" $P/test_points_box.py "$F" data/scale.txt "$O/norms1_7.01.json" ${2:-1} 24122026; says test_points_box "RESULT test at points OK"; }
fresh0() { # the final inequality with the C0 and C7 that were computed just now, the other degrees from logs/
  needscale; f1 final1_fresh0 "$O/degree0.log,logs/degree1.log,logs/degree2.log,logs/degree3.log,logs/degree4.log" 7.01 5000000000 data/scale.txt "$O/chain1_scale.log"; says final1_fresh0 "VERDICT PASS"; within final1_fresh0 $WIDE; }
control() { # name degree expected-verdict : a wrong family, same boxes; then the final inequality with this one log exchanged
  G="$O/family_$1.bin"; "$PY" $P/unpack.py data "$G" $1 > "$O/control_$1.log" 2>&1 || stop "control $1"; degree $2 "$G" control_$1_; rm -f "$G"
  l=""; for i in 0 1 2 3 4; do [ $i = $2 ] && l="$l,$O/control_$1_$i.log" || l="$l,logs/degree$i.log"; done
  needscale; f1 control_$1_final ${l#,} 7.01 5000000000 data/scale.txt "$O/chain1_scale.log"; says control_$1_final "VERDICT $3"; }
refuse() { # check C7 must refuse: a box that is too small, and orbits that cross
  build chain1_defects; run refuse_box "$O/chain1_defects" "$F" 0 3,2,2 4 112 $MEM; says refuse_box "ABORT |h_0|"
  "$PY" $P/unpack.py data "$O/family_collide.bin" collide > "$O/collide.log" 2>&1; run refuse_collide "$O/chain1_defects" "$O/family_collide.bin" 0 14,9,6 4 112 $MEM; rm -f "$O/family_collide.bin"; says refuse_collide "ABORT"; }
ranges1() { build chain1_ranges; r() { n=$1; shift; run $n "$O/chain1_ranges" "$F" 640,256,160 $WIDE "$@"; }
  r chain1_ranges; says chain1_ranges "RESULT C8 PASS"; r chain1_ranges_gm 1 1.01; says chain1_ranges_gm "RESULT C8 FAIL"; }
ranges2() { r() { n=$1; shift; run $n "$PY" $P/chain2_ranges.py "$F" 512,270,216 $WIDE "$@"; }
  r chain2_ranges; says chain2_ranges "RESULT C8 second method PASS"; r chain2_ranges_gm 1 1.01; says chain2_ranges_gm "RESULT C8 second method FAIL"; }
points() { run points "$PY" $P/chain1_points.py "$F" $(logs logs) $1 20261224; says points "RESULT points OK"; }
defects2() { run defects2 "$PY" $P/chain2_defects.py "$F" "$O/norms2.json" $BOXES2; says defects2 "RESULT norms written"; }
wrong2() { G="$O/wrong2_$1.bin"; "$PY" $P/unpack.py data "$G" $1 > "$O/wrong2_$1.log" 2>&1 || stop "wrong2 $1"; run wrong2_$1 "$PY" $P/chain2_defects.py "$G" "$O/wrong2_$1.json" $BOXES degree0; rm -f "$G"; says wrong2_$1 "RESULT degree 0 written"; }
within2() { # the same comparison for the output of chain2_final.py; its rounded numbers are enlarged by 1 km and by 5 per cent first
  awk -v a=$2 -v b=$3 -v c=$4 -v d=$5 -v e=$6 '/^displacement km: Jupiter/ { n++; if ($4 + 1 < a && $6 + 1 < b && $8 + 1 < c && $13 * 1.05 < d && $14 * 1.05 < e) k++ } END { exit !(n == 1 && k == 1) }' "$O/$1.log" || stop "$1: displacement larger than the allowance of C8"
  echo "ok   $1: $(grep '^displacement' "$O/$1.log" | cut -c14-), below the allowance of C8"; }
final2() { # the statements from the bounds of chain 2 alone
  needscale; J="$O/chain2_scale.json"; N="$O/norms2.json"
  echo $BALLS | tr ',' '\n' | while read a y; do n=chain2_final_${a}km_$y; f2 $n "$N" $a $y "$J"; says $n "VERDICT PASS"; within2 $n $WIDE; done || exit 1
  echo $TOOFAR | tr ',' '\n' | while read a y; do n=chain2_final_${a}km_$y; f2 $n "$N" $a $y "$J"; says $n "VERDICT FAIL"; done || exit 1
  f2 chain2_final_rho "$N" 7.01 5000000000 "$O/chain2_scale_rho.json"; says chain2_final_rho "VERDICT FAIL"
  for c in freq mass coef; do f2 chain2_final_$c "$N" 7.01 5000000000 "$J" "$O/wrong2_$c.json"; says chain2_final_$c "VERDICT FAIL"; done; }
small() { # the two chains against each other on a small wrong family
  build chain1_defects; T=$P/test_small_family.py; run small_make "$PY" $T make "$F" "$O/small.bin"; says small_make "RESULT small"; for i in 0 1 2 3 4; do run small$i "$O/chain1_defects" "$O/small.bin" $i 9,5,4 3 84 $MEM 9,5,4; says small$i "RESULT degree $i done"; done
  run small_chain2 "$PY" $P/chain2_defects.py "$O/small.bin" "$O/small.json" 9,5,4 9,5,4 9,5,4 9,5,4 9,5,4; says small_chain2 "RESULT norms written"
  run small_compare "$PY" $T compare "$O/small.json" "$O/small0.log,$O/small1.log,$O/small2.log,$O/small3.log,$O/small4.log"; says small_compare "RESULT small family OK"; }
inverse() { run inverse "$PY" $P/test_inverse.py $P/chain2_defects.py; says inverse "RESULT inverse OK"; } # Lemma 6 in chain 2 without and with noise in the start value
integrate() { build test_integrate; T=$P/test_normal_form.py; run integrate_prep "$PY" $T prep "$O" "$F"; run integrate_init "$PY" $T init "$O"; run integrate_init4 "$PY" $T init4 "$O"; says integrate_init "RESULT init"; says integrate_init4 "RESULT init4"
  for x in 0 1 1000 s3e-07 s1e-06 s3e-06; do "$O/test_integrate" "$O/init_$x.txt" 3.27 28 > "$O/out_$x.txt" || stop "integration $x"; done
  run integrate_cmp "$PY" $T cmp "$O" 0,1,1000; says integrate_cmp "RESULT cmp"; run integrate_cmp4 "$PY" $T cmp4 "$O"; says integrate_cmp4 "RESULT cmp4"; }
family() { [ -f "$F" ] || unpack; }
case $STAGE in
quick) sums; unpack; start; scale; final1 logs; refuse; inverse; small; ranges2; points 1; degree 0; says degree0 "RESULT degree 0 done"; echo "C0 $(grep DEFECT "$O/degree0.log")"; fresh0
  echo "note: C1 to C4 and C6 were read from logs/, not computed; only the stage full repeats the proof";;
full) sums; unpack; start; scale; refuse; inverse; small; for i in 0 1 2 3 4; do degree $i; says degree$i "RESULT degree $i done"; done; final1 "$O" 3; ranges1; ranges2; points 3
  for c in "freq 0 FAIL" "mass 0 FAIL" "coef 0 FAIL" "theta1 1 FAIL" "phi1 1 FAIL" "phi2 2 FAIL" "phi3 3 FAIL" "phi3b 3 FAIL" "n1x2 4 FAIL"; do control $c; done
  defects2; for c in freq mass coef; do wrong2 $c; done; final2; integrate;;
sums | unpack) $STAGE;;
degree[0-4]) family; i=${STAGE#degree}; degree $i; says degree$i "RESULT degree $i done";;
final1) family; final1 "$O" 3;;
points) family; points 3;;
start | scale | refuse | inverse | small | ranges1 | ranges2 | defects2 | final2 | integrate) family; $STAGE;;
control-*) family; set -- $(echo "freq 0 FAIL,mass 0 FAIL,coef 0 FAIL,theta1 1 FAIL,phi1 1 FAIL,phi2 2 FAIL,phi3 3 FAIL,phi3b 3 FAIL,n1x2 4 FAIL" | tr ',' '\n' | grep "^${STAGE#control-} "); [ $# = 3 ] || stop "unknown control"; control $1 $2 $3;;
wrong2-*) wrong2 ${STAGE#wrong2-};;
*) stop "unknown stage $STAGE";;
esac
echo "ALL VERIFIED ($STAGE)"
