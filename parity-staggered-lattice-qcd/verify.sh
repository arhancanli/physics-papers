#!/bin/sh
# Runs the programs (floating point tests of finite identities and inequalities; this does NOT verify the proofs).
# About ten seconds, about 100 MB. PY selects the Python interpreter (numpy and matplotlib are needed).
D=$(cd "$(dirname "$0")" && pwd); PY=${PY:-python3}; T=$(mktemp -d) || exit 1; bad=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
mkdir -p "$D/logs"
run() { name=$1; shift; "$PY" -B "$D/programs/$name.py" "$@" > "$D/logs/$name.log" 2>"$T/err"; if grep -q "^RESULT ok" "$D/logs/$name.log"; then echo "$name: ok"; else echo "$name: FAIL"; cat "$T/err"; bad=1; fi; }
run su3_identities 1; run transfer_toy 1; run one_step_toy 1; run real_theta 1; run figure "$T/figure1.pdf"
rm -f "$T/err" "$T/figure1.pdf"; rmdir "$T"
if [ $bad -eq 0 ]; then echo "ALL PROGRAMS RAN AS EXPECTED (this does not verify the proofs)"; else echo "SOMETHING FAILED"; exit 1; fi
