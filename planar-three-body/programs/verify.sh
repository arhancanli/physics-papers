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
FAMILY=47d661477da0729a7b3f61274977fb37321c8a6ec50814baa17c13210a48d43e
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
within() { # the displacements of C10 must be smaller than the allowances used in C8 (ranges1, ranges2): km for x1, x2, x1-x2, units for u1, u2
  awk -v a=$2 -v b=$3 -v c=$4 -v d=$5 -v e=$6 '/^displacement km Jupiter/ { n++; if ($4 < a && $6 < b && $8 < c && $11 < d && $12 < e) k++ } END { exit !(n == 1 && k == 1) }' "$O/$1.log" || stop "$1: displacement larger than the allowance of C8"
  echo "ok   $1: displacement below the allowance of C8 ($2 $3 $4 km, $5 $6)"; }
final1() { # folder with the logs
  for a in "1 5000000000" "3 5000000000" "10 100000000" "1 100000000000"; do set -- "$1" $a; run final1_$2km_$3 "$PY" $P/chain1_final.py "$F" $(logs "$1") $2 $3 "$O/norms1.json"; says final1_$2km_$3 "VERDICT PASS"
    case $2 in 1) within final1_$2km_$3 1000 5000 6000 2e-6 5e-6;; 3) within final1_$2km_$3 2400 11500 13800 4e-6 8.3e-6;; 10) within final1_$2km_$3 9500 45000 54000 1.6e-5 3.3e-5;; esac; done
  run final1_3.5km "$PY" $P/chain1_final.py "$F" $(logs "$1") 3.5 5000000000; says final1_3.5km "VERDICT FAIL"
  run final1_1km_5000000000 "$PY" $P/chain1_final.py "$F" $(logs "$1") 1 5000000000 "$O/norms1.json"; run final1_balls "$PY" $P/chain2_final.py "$O/norms1.json" 1; says final1_balls "VERDICT PASS"; }
fresh0() { # the final inequality with the C0 and C7 that were computed just now, the other degrees from logs/
  run final1_fresh0 "$PY" $P/chain1_final.py "$F" "$O/degree0.log,logs/degree1.log,logs/degree2.log,logs/degree3.log,logs/degree4.log" 1 5000000000; says final1_fresh0 "VERDICT PASS"; within final1_fresh0 1000 5000 6000 2e-6 5e-6; }
control() { # name degree expected-verdict : a wrong family, same boxes; then the final inequality with this one log exchanged
  G="$O/family_$1.bin"; "$PY" $P/unpack.py data "$G" $1 > "$O/control_$1.log" 2>&1 || stop "control $1"; degree $2 "$G" control_$1_; rm -f "$G"
  l=""; for i in 0 1 2 3 4; do [ $i = $2 ] && l="$l,$O/control_$1_$i.log" || l="$l,logs/degree$i.log"; done
  run control_$1_final "$PY" $P/chain1_final.py "$F" ${l#,} 1 5000000000; says control_$1_final "VERDICT $3"; }
refuse() { # check C7 must refuse: a box that is too small, and orbits that cross
  build chain1_defects; run refuse_box "$O/chain1_defects" "$F" 0 3,2,2 4 112 $MEM; says refuse_box "ABORT |h_0|"
  "$PY" $P/unpack.py data "$O/family_collide.bin" collide > "$O/collide.log" 2>&1; run refuse_collide "$O/chain1_defects" "$O/family_collide.bin" 0 14,9,6 4 112 $MEM; rm -f "$O/family_collide.bin"; says refuse_collide "ABORT"; }
ranges1() { build chain1_ranges; r() { n=$1; shift; run $n "$O/chain1_ranges" "$F" "$@"; }
  r ranges1_1km 640,256,160 1000 5000 6000 2e-6 5e-6; says ranges1_1km "RESULT C8 PASS"; r ranges1_3km 640,256,160 2400 11500 13800 4e-6 8.3e-6; says ranges1_3km "RESULT C8 PASS"
  r ranges1_10km 640,256,160 9500 45000 54000 1.6e-5 3.3e-5; says ranges1_10km "RESULT C8 PASS"; r ranges1_gm 640,256,160 1000 5000 6000 2e-6 5e-6 1 1.01; says ranges1_gm "RESULT C8 FAIL"; }
ranges2() { r() { n=$1; shift; run $n "$PY" $P/chain2_ranges.py "$F" "$@"; }
  r ranges2_1km 512,270,216 1000 5000 6000 2e-6 5e-6; says ranges2_1km "RESULT C8 second method PASS"; r ranges2_3km 512,270,216 2400 11500 13800 4e-6 8.3e-6; says ranges2_3km "RESULT C8 second method PASS"
  r ranges2_10km 512,270,216 9500 45000 54000 1.6e-5 3.3e-5; says ranges2_10km "RESULT C8 second method PASS"; r ranges2_gm 512,270,216 1000 5000 6000 2e-6 5e-6 1 1.01; says ranges2_gm "RESULT C8 second method FAIL"; }
points() { run points "$PY" $P/chain1_points.py "$F" $(logs logs) $1 20261224; says points "RESULT points OK"; }
defects2() { run defects2 "$PY" $P/chain2_defects.py "$F" "$O/norms2.json" $BOXES2; says defects2 "RESULT norms written"; }
wrong2() { G="$O/wrong2_$1.bin"; "$PY" $P/unpack.py data "$G" $1 > "$O/wrong2_$1.log" 2>&1 || stop "wrong2 $1"; run wrong2_$1 "$PY" $P/chain2_defects.py "$G" "$O/wrong2_$1.json" $BOXES degree0; rm -f "$G"; says wrong2_$1 "RESULT degree 0 written"; }
within2() { # the same comparison for the output of chain2_final.py; its rounded numbers are enlarged by 1 km and by 5 per cent first
  awk -v a=$2 -v b=$3 -v c=$4 -v d=$5 -v e=$6 '/^displacement km: Jupiter/ { n++; if ($4 + 1 < a && $6 + 1 < b && $8 + 1 < c && $13 * 1.05 < d && $14 * 1.05 < e) k++ } END { exit !(n == 1 && k == 1) }' "$O/$1.log" || stop "$1: displacement larger than the allowance of C8"
  echo "ok   $1: displacement below the allowance of C8 ($2 $3 $4 km, $5 $6)"; }
final2() { # the four statements from the bounds of chain 2 alone
  for a in "1 5000000000" "3 5000000000" "10 100000000" "1 100000000000"; do set -- $a; n=final2_$1km_$2; run $n "$PY" $P/chain2_final.py "$O/norms2.json" $1 $2; says $n "VERDICT PASS"
    case $1 in 1) within2 $n 1000 5000 6000 2e-6 5e-6;; 3) within2 $n 2400 11500 13800 4e-6 8.3e-6;; 10) within2 $n 9500 45000 54000 1.6e-5 3.3e-5;; esac; done
  run final2_3.5km "$PY" $P/chain2_final.py "$O/norms2.json" 3.5 5000000000; says final2_3.5km "VERDICT FAIL"
  for c in freq mass coef; do run final2_$c "$PY" $P/chain2_final.py "$O/norms2.json" 1 5000000000 "$O/wrong2_$c.json"; says final2_$c "VERDICT FAIL"; done; }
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
quick) sums; unpack; final1 logs; refuse; inverse; small; ranges2; points 1; degree 0; says degree0 "RESULT degree 0 done"; echo "C0 $(grep DEFECT "$O/degree0.log")"; fresh0
  echo "note: C1 to C4 and C6 were read from logs/, not computed; only the stage full repeats the proof";;
full) sums; unpack; refuse; inverse; small; for i in 0 1 2 3 4; do degree $i; says degree$i "RESULT degree $i done"; done; final1 "$O"; ranges1; ranges2; points 3
  for c in "freq 0 FAIL" "mass 0 FAIL" "coef 0 FAIL" "theta1 1 FAIL" "phi1 1 FAIL" "phi2 2 FAIL" "phi3 3 PASS" "phi3b 3 FAIL" "n1x2 4 FAIL"; do control $c; done
  defects2; for c in freq mass coef; do wrong2 $c; done; final2; integrate;;
sums | unpack) $STAGE;;
degree[0-4]) family; i=${STAGE#degree}; degree $i; says degree$i "RESULT degree $i done";;
final1) family; final1 "$O";;
points) family; points 3;;
refuse | inverse | small | ranges1 | ranges2 | defects2 | final2 | integrate) family; $STAGE;;
control-*) family; set -- $(echo "freq 0 FAIL,mass 0 FAIL,coef 0 FAIL,theta1 1 FAIL,phi1 1 FAIL,phi2 2 FAIL,phi3 3 PASS,phi3b 3 FAIL,n1x2 4 FAIL" | tr ',' '\n' | grep "^${STAGE#control-} "); [ $# = 3 ] || stop "unknown control"; control $1 $2 $3;;
wrong2-*) wrong2 ${STAGE#wrong2-};;
*) stop "unknown stage $STAGE";;
esac
echo "ALL VERIFIED ($STAGE)"
