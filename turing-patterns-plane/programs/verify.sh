#!/bin/sh
# Runs the programs. This does NOT verify the proofs in the paper: it checks the inequalities that the proofs use.
# usage: sh verify.sh [PYTHON] [OUTPUT FOLDER] [PARTS]      needs numpy, scipy, python-flint
#   S1 stripes, program 1      S2 stripes, program 2      H1 hexagons, program 1 (15 min)      H2 hexagons, program 2 (6 min)
#   C  controls: patterns that exist but are unstable, the stability programs must refuse them
#   T  floating-point tests with other discretisations (no proof; needs the files of S1 and H1)
PY=${1:-python3}; OUT=${2:-out}; PARTS=${3:-"S1 S2 H1 H2 C T"}; P=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT/data" "$OUT/logs"; cd "$OUT" || exit 1; bad=0
export OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-2} OMP_NUM_THREADS=${OMP_NUM_THREADS:-2} VECLIB_MAXIMUM_THREADS=${VECLIB_MAXIMUM_THREADS:-2}
go() { log=logs/$1.log; want=$2; shift 2; $WRAP "$PY" -I -B "$@" > "$log" 2>&1; if grep -q "$want" "$log"; then echo "ok    $log: $(grep "$want" "$log" | tail -1 | cut -c1-150)"; else echo "FAIL  $log"; bad=1; fi; }
RINGS="0.0099:0.014 0.014:0.02 0.02:0.04 0.04:0.1 0.1:1"
for p in $PARTS; do case $p in
S1) go S1_exist "RESULT exist PASS" "$P/exist.py" "$P/data/stripe_sol.npz" data/s1.npz 24 60
   go S1_positive "RESULT positive PASS" "$P/positive.py" data/s1.npz
   go S1_near0 "RESULT near0 PASS" "$P/near0.py" data/s1.npz 0.035 20 60 100 2
   go S1_cells "RESULT stab PASS" "$P/stab.py" data/s1.npz 0.035
   go S1_cover "RESULT cover PASS" "$P/cover.py" 0.035 1 logs/S1_cells.log;;
S2) go S2_exist "RESULT second-exist PASS" "$P/second.py" exist "$P/data/stripe_sol.npz" data/s2.npz 20 50
   go S2_near0 "RESULT second-origin PASS" "$P/second.py" origin data/s2.npz 0.035 22 56 100 2 0.5
   go S2_cells "RESULT second-cells PASS" "$P/second.py" cells data/s2.npz 0.035
   go S2_cover "RESULT cover PASS" "$P/cover.py" 0.035 1 logs/S2_cells.log;;
H1) go H1_exist "RESULT exist PASS" "$P/exist.py" "$P/data/hex_sol.npz" data/h1.npz 20 44
   go H1_positive "RESULT positive PASS" "$P/positive.py" data/h1.npz
   go H1_near0 "RESULT near0 PASS" "$P/near0.py" data/h1.npz 0.01 14 48 66 2
   n=0; for r in $RINGS; do n=$((n+1)); go H1_cells$n "RESULT stab PASS" "$P/stab.py" data/h1.npz ${r%:*} ${r#*:}; done
   go H1_cover "RESULT cover PASS" "$P/cover.py" 0.01 0 logs/H1_cells1.log logs/H1_cells2.log logs/H1_cells3.log logs/H1_cells4.log logs/H1_cells5.log;;
H2) go H2_exist "RESULT second-exist PASS" "$P/second.py" exist "$P/data/hex_sol.npz" data/h2.npz 20 44
   go H2_near0 "RESULT second-origin PASS" "$P/second.py" origin data/h2.npz 0.01 13 48 66 2 0.5
   n=0; for r in $RINGS; do n=$((n+1)); go H2_cells$n "RESULT second-cells PASS" "$P/second.py" cells data/h2.npz ${r%:*} ${r#*:}; done
   go H2_cover "RESULT cover PASS" "$P/cover.py" 0.01 0 logs/H2_cells1.log logs/H2_cells2.log logs/H2_cells3.log logs/H2_cells4.log logs/H2_cells5.log;;
C) go C_stripe_input "stripe k 0.8500" "$P/genstripe.py" 68 90 289 400 data/cs.npz
   go C_stripe_exist1 "RESULT exist PASS" "$P/exist.py" data/cs.npz data/cs1.npz 24 60
   go C_stripe_exist2 "RESULT second-exist PASS" "$P/second.py" exist data/cs.npz data/cs2.npz 20 50
   go C_stripe_near01 "RESULT near0 FAIL" "$P/near0.py" data/cs1.npz 0.035 20 60 100 2
   go C_stripe_near02 "RESULT second-origin FAIL" "$P/second.py" origin data/cs2.npz 0.035 22 56 100 2 0.5
   go C_stripe_cells1 "RESULT stab FAIL" "$P/stab.py" data/cs1.npz 0.035
   go C_stripe_cells2 "RESULT second-cells FAIL" "$P/second.py" cells data/cs2.npz 0.035
   go C_hex_input "RESULT gen done" "$P/gen.py" 56 240 95 169 100 data/ch.npz
   go C_hex_exist1 "RESULT exist PASS" "$P/exist.py" data/ch.npz data/ch1.npz 20 44
   go C_hex_exist2 "RESULT second-exist PASS" "$P/second.py" exist data/ch.npz data/ch2.npz 20 44
   go C_hex_cells1 "RESULT stab FAIL" "$P/stab.py" data/ch1.npz 0.15 1
   go C_hex_cells2 "RESULT second-cells FAIL" "$P/second.py" cells data/ch2.npz 0.15 1;;
T) go T_uniform "k=1 neutral" "$P/uniform_state.py"
   go T_spectrum_col "rss MB" "$P/test_spectrum.py" col 33
   go T_spectrum_fd "Richardson" "$P/test_spectrum.py" fd 40 52 64 76 88
   go T_stripes "control k=.85" "$P/test_stripes.py"
   go T_cells_H "Lam" "$P/test_cells.py" data/h1.npz
   go T_cells_S "Lam" "$P/test_cells.py" data/s1.npz
   go T_energy_S "xi 0.035" "$P/test_energy.py" data/s1.npz 60 20 1 2 0.01 0.035;;
esac; done
[ $bad = 0 ] && echo "ALL PROGRAMS GAVE THE EXPECTED RESULT" || { echo "SOME PROGRAM FAILED"; exit 1; }
