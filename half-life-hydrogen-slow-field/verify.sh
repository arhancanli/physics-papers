#!/bin/sh
# Runs the programs of this folder in floating point and writes new output to a temporary folder. This does not verify the proofs: they are on paper.
# Three controls contain a deliberate mistake (a constant outside the allowed range; a wrong sign; levels with too small a share). They must FAIL.
# PY selects the interpreter. GUARD may name a program that is asked before every run (argument: megabytes) and can refuse with a non-zero exit code.
cd "$(dirname "$0")/programs" || exit 1
PY=${PY:-python3}; GUARD=${GUARD:-true}; B=${BUILD:-$(mktemp -d)}; bad=0
good() { n=$1; shift; $GUARD 95 >&2 || { echo "REFUSED $n"; exit 75; }; "$@" > "$B/$n.log" 2>&1
  if [ $? -eq 0 ] && grep -q "^RESULT .*\(PASSED\|DONE\|growth\)" "$B/$n.log" && ! grep -q "FAIL" "$B/$n.log"; then echo "$n: as expected"; else echo "$n: FAILED"; bad=1; fi; }
control() { n=$1; shift; $GUARD 95 >&2 || { echo "REFUSED $n"; exit 75; }; "$@" > "$B/$n.log" 2>&1
  if [ $? -ne 0 ] && grep -q "^RESULT .*FAIL" "$B/$n.log"; then echo "$n: fails, as it must"; else echo "$n: DID NOT FAIL"; bad=1; fi; }
good check_constants "$PY" -B check_constants.py
good check_formulas "$PY" -B check_formulas.py
good pencil_model "$PY" -B pencil_model.py
good hydrogen_growth "$PY" -B hydrogen_growth.py
good analyse "$PY" -B analyse.py "$B"
good rate_check "$PY" -B rate_check.py
good figure "$PY" -B figure.py "$B/figure1.pdf"
control control_check_constants "$PY" -B check_constants.py --control
control control_check_formulas "$PY" -B check_formulas.py --control
control control_pencil_model "$PY" -B pencil_model.py --control
echo "output in $B"
if [ $bad -eq 0 ]; then echo "ALL PROGRAMS RAN AS EXPECTED (this does not verify the proofs)"; else echo "SOME PROGRAMS DID NOT RUN AS EXPECTED"; exit 1; fi
