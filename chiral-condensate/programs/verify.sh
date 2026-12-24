#!/bin/sh
# sh programs/verify.sh PYTHON STAGE OUTPUT_FOLDER
# STAGE = quick (certificates of program 1, lattice sums, algebra, controls: about one minute)
#       | full  (quick, the certificates of program 2 and all tests: 10 to 30 minutes)
#       | the name of one check, see "check" below
# Needs a C++17 compiler ($CXX, default c++) and Python with the packages of requirements.txt. Last line: ALL VERIFIED, or FAILED and exit code 1.
PY=${1:-python3}; STAGE=${2:-quick}; OUT=${3:-verify-out}; CXX=${CXX:-c++}; P=$(cd "$(dirname "$0")" && pwd); S=$P/second
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
stop() { echo "FAILED: $*"; exit 1; }
"$PY" -c 'import numpy, scipy, flint' 2>/dev/null || stop "Python packages missing, see requirements.txt"
command -v "$CXX" >/dev/null 2>&1 || stop "no C++ compiler"
mkdir -p "$OUT" && OUT=$(cd "$OUT" && pwd) || stop "output folder"
C="$OUT/inequality_1"; N=
has() { grep -q -- "$1" "$OUT/$N.log" || { tail -5 "$OUT/$N.log"; stop "$N: expected '$1'"; }; echo "ok   $N: $(grep -- "$1" "$OUT/$N.log" | tail -1 | cut -c1-140)"; }
run() { "$@" > "$OUT/$N.log" 2>&1; }
build() { [ -x "$C" ] || "$CXX" -O3 -std=c++17 -ffp-contract=off -o "$C" $P/inequality_1.cpp || stop "compiling inequality_1.cpp"; }
sums() { [ -f "$P/../SHA256SUMS" ] || return 0; (cd "$P/.." && "$PY" - <<'EOF'
import hashlib
for line in open('SHA256SUMS'):
    h, name = line.split(None, 1)
    assert hashlib.sha256(open(name.strip().lstrip('*'), 'rb').read()).hexdigest() == h, name
print('ok   checksums')
EOF
) || stop "checksums"; }
check() { N=$1; case $N in
  # Lemma 6.2, program 1; controls with wrong numbers must be refuted
  inequality_1_half)    build; run "$C" 1 2 777600 21600 2920 0.3 6000000; has "RESULT CERTIFIED F>0 beta=1/2 a=777600 b=21600 mu=2920 " ;;
  inequality_1_quarter) build; run "$C" 1 4 974800 17700 2456 0.3 6000000; has "RESULT CERTIFIED F>0 beta=1/4 a=974800 b=17700 mu=2456 " ;;
  control_beta)         build; run "$C" 3 5 777600 21600 2920 0.3 300000;  has "RESULT NOT CERTIFIED beta=3/5"; has REFUTED ;;
  control_b)            build; run "$C" 1 2 777600 15000 2920 0.3 300000;  has "RESULT NOT CERTIFIED beta=1/2 a=777600 b=15000"; has REFUTED ;;
  # Lemma 6.2, program 2
  inequality_2_half)    run "$PY" $P/inequality_2.py 1/2 777600 21600 2920; has "RESULT second program: F>0 certified, beta=1/2 a=486/625 b=27/1250 mu=73/25000 " ;;
  inequality_2_quarter) run "$PY" $P/inequality_2.py 1/4 974800 17700 2456; has "RESULT second program: F>0 certified, beta=1/4 a=2437/2500 b=177/10000 mu=307/125000 " ;;
  # Lemma 4.2 and Section 9
  lattice_sum_4)        run "$PY" $P/lattice_sum.py 4 24;      has "RESULT J_4 <= 0.68384" ;;
  lattice_sum_3)        run "$PY" $P/lattice_sum.py 3 24;      has "RESULT J_3 <= 1.2624"; has "W between \[1.5094.*and \[1.5163" ;;
  lattice_sum_time_8)   run "$PY" $P/lattice_sum_time.py 8 20; has "RESULT J^(Nt) <= 0.714643 for every even Nt >= 8" ;;
  lattice_sum_time_6)   run "$PY" $P/lattice_sum_time.py 6 20; has "RESULT J^(Nt) <= 0.733220 for every even Nt >= 6" ;;
  lattice_sum_time_4)   run "$PY" $P/lattice_sum_time.py 4 20; has "RESULT J^(Nt) <= 0.790551 for every even Nt >= 4" ;;
  lattice_sums_direct)  run "$PY" $S/lattice_sums_direct.py;   has "RESULT lattice sums PASS" ;;
  # tests of the algebra, of Proposition 3.3 and of Lemma 6.1
  ingredients)          run "$PY" $P/ingredients.py;           has "RESULT ingredients PASS" ;;
  kernel)               run "$PY" $S/kernel.py;                has "RESULT kernel PASS" ;;
  signs)                run "$PY" $S/signs.py;                 has "RESULT signs PASS" ;;
  ring)                 run "$PY" $S/ring.py;                  has "RESULT ring PASS" ;;
  gaussian_domination)  run "$PY" $S/gaussian_domination.py;   has "RESULT Gaussian domination PASS" ;;
  onelink_formula)      run "$PY" $S/onelink_formula.py;       has "RESULT one-link formula PASS" ;;
  formulas)             run "$PY" $S/formulas.py;              has "RESULT formulas PASS" ;;
  # tests of F and of inequality (5.2)
  spot)                 build; run "$PY" $P/spot.py "$C";      has "RESULT .* PASS" ;;
  lower_bound_test)     run "$PY" $P/lower_bound_test.py;      has "RESULT lower bound PASS" ;;
  inequality_grid)      run "$PY" $S/inequality_grid.py;       has "RESULT grid PASS" ;;
  inequality_true)      run "$PY" $S/inequality_true.py;       has "RESULT true left side PASS" ;;
  compare)              build; run "$PY" $S/compare.py "$C" $S/inequality_true.py; has "RESULT comparison PASS" ;;
  # small lattices, exact determinant: name monte_carlo_d<dimension>_L<side>_beta<beta>
  monte_carlo_2d)       run "$PY" $S/monte_carlo_2d.py 120;    has "RESULT Monte Carlo 4x4 PASS" ;;
  monte_carlo_d2_L4_*)  run "$PY" $P/monte_carlo.py 2 4 "${N##*beta}" 0.1 32 200; has "RESULT Monte Carlo PASS" ;;
  monte_carlo_d4_L2_*)  run "$PY" $P/monte_carlo.py 4 2 "${N##*beta}" 0.1 16 120; has "RESULT Monte Carlo PASS" ;;
  monte_carlo_d4_L4_*)  run "$PY" $P/monte_carlo.py 4 4 "${N##*beta}" 0.1 2 10;   has "RESULT Monte Carlo PASS" ;;
  *) stop "unknown stage or check: $N" ;; esac; }
QUICK="inequality_1_half inequality_1_quarter control_beta control_b lattice_sum_4 lattice_sum_3 lattice_sum_time_8 lattice_sum_time_6 lattice_sum_time_4 ingredients kernel signs formulas spot"
FULL="$QUICK inequality_2_half inequality_2_quarter lattice_sums_direct ring gaussian_domination onelink_formula lower_bound_test inequality_grid inequality_true compare monte_carlo_2d
 monte_carlo_d2_L4_beta0 monte_carlo_d2_L4_beta0.5 monte_carlo_d2_L4_beta3 monte_carlo_d4_L2_beta0.5 monte_carlo_d4_L2_beta3 monte_carlo_d4_L4_beta0 monte_carlo_d4_L4_beta0.5"
case $STAGE in quick) L=$QUICK ;; full) L=$FULL ;; *) L=$STAGE ;; esac
case $STAGE in quick|full) sums ;; esac
for c in $L; do check $c; done
echo "ALL VERIFIED (stage $STAGE)"
