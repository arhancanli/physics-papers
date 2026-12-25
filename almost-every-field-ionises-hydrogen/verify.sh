#!/bin/sh
# Runs the programs (floating point illustrations; this does NOT verify the proofs). About three minutes, below 150 MB.
# FULL=1 repeats all runs of the one-dimensional toy. PY selects the Python interpreter (numpy, mpmath, matplotlib).
D=$(cd "$(dirname "$0")" && pwd); PY=${PY:-python3}; T=$(mktemp -d) || exit 1; bad=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
say() { if [ "$1" -eq 0 ]; then echo "$2: ok"; else echo "$2: FAIL"; bad=1; fi; }
ran() { grep -q "^RESULT ok" "$T/$1.log"; say $? "$1"; }
"$PY" -B "$D/programs/amplitude_limit.py" > "$T/amplitude_limit.log" 2>&1; ran amplitude_limit
"$PY" -B "$D/programs/floquet_matrix.py" > "$T/floquet_matrix.log" 2>&1; ran floquet_matrix
if [ "${FULL:-0}" = 1 ]; then "$PY" -B "$D/programs/toy_1d.py" full > "$T/toy_1d.log" 2>&1; else "$PY" -B "$D/programs/toy_1d.py" > "$T/toy_1d.log" 2>&1; fi; ran toy_1d
"$PY" -B "$D/programs/figure.py" "$T/floquet_matrix.log" "$T/figure1.pdf" > "$T/figure.log" 2>&1; ran figure
echo "output: $T   reference: $D/logs"
if [ $bad -eq 0 ]; then echo "ALL PROGRAMS RAN AS EXPECTED (this does not verify the proofs)"; else echo "SOMETHING FAILED"; exit 1; fi
