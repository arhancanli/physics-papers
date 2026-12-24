#!/bin/sh
# sh verify.sh PYTHON STAGE [OUT] : one stage of the computation; all logs and matrices go to OUT (default: out). Order: see README. "all" runs everything.
CC=${CC:-$(command -v cc || command -v gcc || command -v clang)}; export CC; PY=$1; ST=$2; O=${3:-out}; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$O"; T=${THREADS:-2}; export OPENBLAS_NUM_THREADS=$T OMP_NUM_THREADS=$T
run() { n=$1; shift; echo "START $n $(date -u)" >&2; "$@" > "$O/$n.log" 2> "$O/$n.err"; c=$?; [ $c -eq 0 ] || tail -3 "$O/$n.err"; grep -h '^RESULT\|^SUP' "$O/$n.log" | tail -4; return $c; }
fails() { n=$1; shift; "$@" > "$O/$n.log" 2> "$O/$n.err"; if grep -q '^RESULT.*FAIL' "$O/$n.log"; then echo "RESULT control $n fails, as it must: OK"; else echo "RESULT control $n did not fail: BAD"; tail -3 "$O/$n.err"; exit 1; fi; }
COLS="$O/E1.log $O/E2.log $O/E3.log $O/E4.log"
case $ST in
 S) run S $PY -B "$D/bounds.py" S 0.32,0.50,0.14,0.30,0.48,0.12 && echo "RESULT suprema OK";;
 C) s=$(awk '/^SUP theta 0.32/{print $NF}' "$O/S.log"); t=$(awk '/^SUP theta 0.30/{print $NF}' "$O/S.log")
    run C8 $PY -B "$D/bounds.py" C 0.32 8 64 $s && run C12 $PY -B "$D/bounds.py" C 0.32 12 64 $s && run C11 $PY -B "$D/bounds.py" C 0.30 11 62 $t && echo "RESULT constants OK";;
 E1) run E1 $PY -B "$D/bounds.py" E 0 310 500 4 8 8;;
 E2) run E2 $PY -B "$D/bounds.py" E 1240 1500 2000 5 8 8;;
 E3) run E3 $PY -B "$D/bounds.py" E 1500 1720 2000 5 8 8;;
 E4) run E4 $PY -B "$D/bounds.py" E 1720 2000 2000 4 14 8;;
 A8) run A8 $PY -B "$D/matrix_ball.py" "$O/a8" 64 8 500 0.32 $T $COLS;;
 A12) run A12 $PY -B "$D/matrix_ball.py" "$O/a12" 64 12 440 0.32 $T $COLS;;
 B11) run B11 $PY -B "$D/second.py" "$O/b11" 62 11 440 0.30 $T $COLS;;
 FA8) run FA8 $PY -B "$D/final.py" "$O/a8" 3e-6 "$O/S.log" "$O/C8.log" $COLS;;
 FA12) run FA12 $PY -B "$D/final.py" "$O/a12" 3e-6 "$O/S.log" "$O/C12.log" $COLS;;
 FB11) run FB11 $PY -B "$D/second_final.py" "$O/b11" 3e-6 "$O/S.log" "$O/C11.log" $COLS;;
 K1) fails K1 env FACTOR=1.00001 $PY -B "$D/final.py" "$O/a12" 3e-6 "$O/S.log" "$O/C12.log" $COLS;;
 K2) fails K2 env EXTRA=5e-6 $PY -B "$D/final.py" "$O/a12" 3e-6 "$O/S.log" "$O/C12.log" $COLS;;
 K3) fails K3 env MIRROR=1 $PY -B "$D/final.py" "$O/a12" 3e-6 "$O/S.log" "$O/C12.log" $COLS;;
 K4) env OMIM=0.127215 $PY -B "$D/matrix_ball.py" "$O/k4" 64 8 420 0.32 $T $COLS > "$O/K4m.log" 2>&1 && grep -h '^RESULT' "$O/K4m.log" && fails K4 $PY -B "$D/final.py" "$O/k4" 3e-6 "$O/S.log" "$O/C8.log" $COLS;;
 K5) fails K5 env SHIFT=1e-5 $PY -B "$D/second_final.py" "$O/b11" 3e-6 "$O/S.log" "$O/C11.log" $COLS;;
 V1|V2|V3) "$CC" -O3 -march=native -o "$O/velocity_$ST" "$D/velocity.c" -lm 2> "$O/$ST.cc"; case $ST in V1) a="4 6 0.05 -3.2 4.8 120 2.7 48 3.1 0.878886 0.127205 0.879086 0.127205 0.878886 0.127405";; V2) a="4 6 0.04 -3.4 5.2 200 2.9 72 3.3 0.878886 0.127205 0.879086 0.127205 0.878886 0.127405";; V3) a="6 6 0.05 -3.2 4.8 120 2.7 48 3.1 0.9022 0.2221 0.9024 0.2221 0.9022 0.2223";; esac
    run $ST "$O/velocity_$ST" "$O/$ST.bin" $a && run ${ST}r $PY -B "$D/velocity_root.py" "$O/$ST.bin" && cat "$O/${ST}r.log" && rm -f "$O/velocity_$ST" "$O/$ST.bin" && echo "RESULT velocity-space run $ST OK";;
 M*) case $ST in M0) a="count 0 4 0.02";; M1) a="count 1 4 0.02";; M2) a="count 2 4 0.02";; M3) a="count 3 4 0.02";; M4) a="count 4 4 0.02";; M1r) a="root 1 4 0.1896 0.119";; M2r) a="root 2 4 0.8789 0.1272";; M3r) a="root 2 3 0.867 0.022";; Mshape) a="shape $O/shape.npz";; esac; run $ST $PY -B "$D/modes.py" $a;;
 all) for s in S C E1 E2 E3 E4 A8 A12 B11 FA8 FA12 FB11 K1 K2 K3 K4 K5 V1 V2 V3 M0 M1 M2 M3 M4 M1r M2r M3r Mshape; do sh "$0" "$PY" $s "$O" || { echo "RESULT stage $s FAIL"; exit 1; }; done; echo "RESULT all stages OK";;
 *) echo "unknown stage"; exit 2;;
esac
