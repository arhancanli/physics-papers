#!/bin/sh
# Runs the certificates (Sections 6 and 9 of the paper) and a check of single formulas, and writes programs/logs/.
# The three controls contain a deliberate mistake (a pair that is not admissible; the wrong sign of the nuclear force). They must FAIL.
# This checks the computer-assisted inequalities. It does not verify the proofs. PY selects the interpreter, CC the C compiler.
# GUARD may name a program that is asked before every run (argument: megabytes) and can refuse with a non-zero exit code.
cd "$(dirname "$0")/programs" || exit 1
PY=${PY:-python3}; CC=${CC:-cc}; GUARD=${GUARD:-true}; B=${BUILD:-$(mktemp -d)}; mkdir -p logs; bad=0
"$CC" -O1 -frounding-math -o "$B/certify_riemann" certify_riemann.c -lm || { echo "certify_riemann.c: does not compile"; exit 1; }
good() { n=$1; shift; $GUARD 300 >&2 || { echo "REFUSED $n"; exit 75; }; "$@" > "logs/$n.log" 2>&1
  if [ $? -eq 0 ] && grep -q "^RESULT .*PASSED" "logs/$n.log" && ! grep -q "FAIL" "logs/$n.log"; then echo "$n: passed"; else echo "$n: FAILED"; bad=1; fi; }
control() { n=$1; shift; $GUARD 300 >&2 || { echo "REFUSED $n"; exit 75; }; "$@" > "logs/$n.log" 2>&1
  if [ $? -ne 0 ] && grep -q "^RESULT .*FAIL" "logs/$n.log"; then echo "$n: fails, as it must"; else echo "$n: DID NOT FAIL"; bad=1; fi; }
good certify_small_gamma "$PY" -B certify_small_gamma.py
good certify_arb "$PY" -B certify_arb.py
good certify_riemann "$B/certify_riemann"
good table_points "$PY" -B table_points.py
good check_formulas "$PY" -B check_formulas.py
control control_certify_arb "$PY" -B certify_arb.py --control
control control_certify_riemann "$B/certify_riemann" control
control control_check_formulas "$PY" -B check_formulas.py --control
if [ $bad -eq 0 ]; then echo "ALL CHECKS PASSED (computer-assisted inequalities and single formulas; the proofs are on paper)"; else echo "SOME CHECKS FAILED"; exit 1; fi
