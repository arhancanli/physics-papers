#!/bin/sh
# Runs the programs. This does NOT verify the proofs in the paper: it checks the inequalities that the proofs use.
# usage: sh verify.sh [PYTHON] [OUTPUT FOLDER] [PARTS]      needs numpy, scipy, python-flint
#   1  program 1, f=2.8: the whole curve, Hopf point, fold (5 min, 170 MB)      1b program 1, f=6.8, zeta=56, and the table of shapes (10 s, 330 MB)
#   2  program 2: seven short intervals and a control that must be refused (3 min, 330 MB)
#   3  program 3: 17 points at f=2.8, and zeta=56 at f=6.8 (2 min, up to 900 MB)    4 same pulse? and floating-point tests (1 min)
#   2full  program 2 on [4.84375, 9.65625] and at f=6.8 (several hours, 3 GB; not part of the default)
PY=${1:-python3}; OUT=${2:-out}; PARTS=${3:-"1 1b 2 3 4"}; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT/data" "$OUT/logs"; cd "$OUT" || exit 1; bad=0
export OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-1} OMP_NUM_THREADS=${OMP_NUM_THREADS:-1}
go() { log=logs/$1.log; want=$2; shift 2; "$PY" -I -B "$@" > "$log" 2>&1; if grep -q "$want" "$log"; then echo "ok    $log: $(grep "$want" "$log" | tail -1 | cut -c1-160)"; else echo "FAIL  $log"; bad=1; fi; }
sw() { export NN=$1; shift; go sweep_$1 "RESULT sweep $1" "$D/sweep.py" "$@"; }
for p in $PARTS; do case $p in
1) export MBMAX=400; unset FF
   export NN=180; go hopf "RESULT hopf .* PASS" "$D/hopf.py" 0.0001220703125
   sw 170 C 4.25 4.75 0.015625 0.0001220703125
   sw 180 D 4.75 4.785473016090691 0.0078125 0.0000009313225746154785       # stops shortly before the Hopf point: INCOMPLETE is expected here
   sw 180 E 4.7856256030499935 5.0 0.0078125 0.0000009313225746154785
   sw 170 A 5.0 6.5 0.015625 0.0001220703125
   sw 170 B 6.5 9.5 0.015625 0.0001220703125
   sw 180 F 9.5 9.625 0.0078125 0.00000762939453125
   export NN=180; go arc "contiguous True curvature True signs before/after (-1, 1)" "$D/arc.py" data/sweep_F.npz fold 0.03125 9.5
   go chain "RESULT chain PASS" "$D/chain.py";;
1b) export MBMAX=600; FF=6.8 NN=430 SAVE=data/point_f68.npz; export FF NN SAVE; go point_f68 "'odd': {'c': 0.6" "$D/step.py" 56.0 0.001953125; unset FF SAVE NN
   go shape "RESULT data/point_f68.npz" "$D/shape.py" data/point_f68.npz;;
2) export MBMAX=400 NU=420 NN=145 OUT="$PWD/logs"; for a in "S1 5.0 5.00390625" "S2 5.5 5.515625" "S3 6.0 6.03125" "S4 6.99609375 7.00390625" "S5 8.0 8.015625" "S6 9.0 9.0078125"; do set -- $a
     go run_lyap_$1 "RESULT lyap .*OK" "$D/lsweep.py" $1 $2 $3 0.00390625 0.0000152587890625; done
   NN=170 NU=440; export NN NU; go run_lyap_S7 "RESULT lyap .*OK" "$D/lsweep.py" S7 4.8436279296875 4.8438720703125 0.0001220703125 0.00000095367431640625
   NN=145 NU=420; go control "z 4.6 h 0.0001220703125 None" "$D/lyap.py" 4.6 0.02 0.3 0.0001220703125; unset OUT NN NU;;
3) export SAVE=data/points.npz; go points "RESULT.*u9.5.*UNSTABLE:1" "$D/points.py" A 4.25,4.7,4.8,5.0,6.0,8.0,9.5,9.65,s9.6,s9.67,s9.6715,u9.6715,u9.67,u9.6,u9.5 . 180
   SAVE=data/points2.npz; go points_zH "RESULT.*zr.*STABLE" "$D/points.py" A zl,zr . 205; [ $(grep -c "NOT DECIDED\|Error" logs/points.log logs/points_zH.log | awk -F: '{s+=$2} END {print s}') = 0 ] || { echo "FAIL  a point is not decided"; bad=1; }
   SAVE=data/points_B.npz; go points_B "RESULT.*STABLE" "$D/points.py" B 56 - ${NB:-420}; unset SAVE;;
4) go same "RESULT same OK" "$D/same.py" . data/points.npz; go same2 "RESULT same OK" "$D/same.py" . data/points2.npz; go same_B "RESULT same OK" "$D/same.py" . data/points_B.npz data/point_f68.npz
   go check_raw "violations 0" "$D/check_raw.py"; go fd "RESULT fd spec done" "$D/fd.py" spec; go fd_B "RESULT fd specB done" "$D/fd.py" specB;;
2full) export MBMAX=6000 NN=170 NU=440 OUT="$PWD/logs"; i=0; set -- 4.84375 4.859375 4.875 4.9375 5.125 5.75 6.5 7.25 8.0 8.5 9.0 9.375 9.5625 9.625 9.65625
   while [ $# -gt 1 ]; do i=$((i+1)); go run_lyap_W$i "RESULT lyap .*OK" "$D/lsweep.py" W$i $1 $2 0.00390625 0.00000095367431640625; shift; done
   FQ=34/5 ZBASE=56 NN=430 NU=1100; export FQ ZBASE; go run_lyap_B56 "RESULT lyap .*OK" "$D/lsweep.py" B56 55.9990234375 56.0009765625 0.00048828125 0.0000019073486328125; unset FQ ZBASE NN NU OUT;;
esac; done
[ $bad = 0 ] && echo "ALL PROGRAMS GAVE THE EXPECTED RESULT" || { echo "SOME PROGRAM FAILED"; exit 1; }
