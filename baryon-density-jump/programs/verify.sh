#!/bin/sh
# sh programs/verify.sh PYTHON STAGE OUTPUT_FOLDER
# STAGE = quick (the three certificates of Lemma 5.2, their control, two counting tests: about one minute)
#       | full  (quick and all tests of the formulas and signs: about 10 minutes, at most about 120 MB of memory)
#       | the name of one check, see "check" below
# Needs a C++17 compiler ($CXX, default c++) and Python with the packages of requirements.txt. Last line: ALL VERIFIED, or FAILED and exit code 1.
PY=${1:-python3}; STAGE=${2:-quick}; OUT=${3:-verify-out}; CXX=${CXX:-c++}; P=$(cd "$(dirname "$0")" && pwd)
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
stop() { echo "FAILED: $*"; exit 1; }
"$PY" -c 'import numpy, mpmath, flint' 2>/dev/null || stop "Python packages missing, see requirements.txt"
command -v "$CXX" >/dev/null 2>&1 || stop "no C++ compiler"
mkdir -p "$OUT" && OUT=$(cd "$OUT" && pwd) || stop "output folder"
B=$OUT/bin; N=
has() { [ "$RC" = "$W" ] || { tail -5 "$OUT/$N.log"; stop "$N: exit code $RC, expected $W"; }; grep -q -- "$1" "$OUT/$N.log" || { tail -5 "$OUT/$N.log"; stop "$N: expected '$1'"; }; echo "ok   $N: $(grep -- "$1" "$OUT/$N.log" | tail -1 | cut -c1-140)"; }
run() { RC=0; "$@" > "$OUT/$N.log" 2>&1 || RC=$?; }   # W is the exit code that must come out: 1 for a control that must be refused
build() { mkdir -p "$B"; [ -x "$B/$1" ] || "$CXX" -O3 -std=c++17 -o "$B/$1" "$P/$1.cpp" || stop "compiling $1.cpp"; }
lib() { mkdir -p "$B"; [ -f "$B/slice.so" ] || "$CXX" -O3 -std=c++17 -shared -fPIC -o "$B/slice.so" "$P/transfer_matrix.cpp" || stop "compiling transfer_matrix.cpp"; }
sums() { [ -f "$P/../SHA256SUMS" ] || return 0; (cd "$P/.." && "$PY" - <<'EOF'
import hashlib
for line in open('SHA256SUMS'):
    h, name = line.split(None, 1)
    assert hashlib.sha256(open(name.strip().lstrip('*'), 'rb').read()).hexdigest() == h, name
print('ok   checksums')
EOF
) || stop "checksums"; }
check() { N=$1; W=0; case $N in
  # Lemma 5.2 (the numerical inequality of Theorem 1.1), three programs; the control asks for a range where it is false
  certificate_1)       run "$PY" "$P/certificate_1.py";           has "RESULT certificate 1 PASS" ;;
  certificate_2)       run "$PY" "$P/certificate_2.py";           has "RESULT certificate 2 PASS" ;;
  certificate_3)       run "$PY" "$P/certificate_3.py";           has "RESULT certificate 3 PASS" ;;
  control_range_1)     W=1; run "$PY" "$P/certificate_1.py" 5 7 1/50;  has "NOT CERTIFIED"; has "RESULT certificate 1 FAIL" ;;
  control_range_2)     W=1; run "$PY" "$P/certificate_2.py" 5 7 1/50;  has "NOT CERTIFIED"; has "RESULT certificate 2 FAIL" ;;
  # counting of excursions and last passages
  last_passages)       run "$PY" "$P/last_passages.py";           has "RESULT last passages PASS" ;;
  excursions)          run "$PY" "$P/excursions.py";              has "RESULT excursions PASS" ;;
  # steps of Lemma 4.2
  gain)                run "$PY" "$P/gain.py";                    has "RESULT gain PASS" ;;
  # exact sums on the 4x4 torus, signed transfer matrix, control with wrong signs, average of the determinant
  loops_4x4_*)         build loops_4x4; run "$B/loops_4x4" "${N##*_M}"; has "RESULT loops M=${N##*_M} PASS" ;;
  transfer_matrix)     lib; for m in 1 2 3 6; do [ -f "$OUT/loops_4x4_M$m.log" ] || { check loops_4x4_M$m; N=transfer_matrix; }; done
                       run "$PY" "$P/transfer_matrix.py" "$B/slice.so" "$OUT/loops_4x4_M1.log" "$OUT/loops_4x4_M2.log" "$OUT/loops_4x4_M3.log" "$OUT/loops_4x4_M6.log"; has "RESULT transfer matrix PASS" ;;
  control_signs)       lib; [ -f "$OUT/loops_4x4_M1.log" ] || { check loops_4x4_M1; N=control_signs; }
                       run "$PY" "$P/transfer_matrix.py" "$B/slice.so" "$OUT/loops_4x4_M1.log" wrong; has "RESULT wrong signs refuted" ;;
  determinant_average) run "$PY" "$P/determinant_average.py";     has "RESULT determinant average PASS" ;;
  beta_positive)       run "$PY" "$P/beta_positive.py";           has "RESULT beta PASS" ;;
  # energies of droplets at zero temperature: name energies_<ring|cube>_M<mass>
  energies_*)          build energies; r=${N#energies_}; run "$B/energies" "${r%%_M*}" "${r##*_M}"; has "RESULT energies PASS" ;;
  *) stop "unknown stage or check: $N" ;; esac; }
QUICK="certificate_1 certificate_2 certificate_3 control_range_1 control_range_2 last_passages gain"
FULL="$QUICK excursions loops_4x4_M1 loops_4x4_M2 loops_4x4_M3 loops_4x4_M6 loops_4x4_M20 transfer_matrix control_signs determinant_average beta_positive
 energies_ring_M1 energies_ring_M6 energies_ring_M20 energies_cube_M1 energies_cube_M3 energies_cube_M6 energies_cube_M20"
case $STAGE in quick) L=$QUICK ;; full) L=$FULL ;; *) L=$STAGE ;; esac
case $STAGE in quick|full) sums ;; esac
for c in $L; do check $c; done
echo "ALL VERIFIED (stage $STAGE)"
