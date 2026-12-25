#!/bin/sh
# Runs the programs (checks of finite identities and simulations; this does NOT verify the proofs).
# Default: exact toy, density count, two short simulations, figure; about a minute, below 200 MB. FULL=1 repeats all runs of Table 1 (about half an hour).
# PY selects the Python interpreter (numpy, matplotlib), CC the C compiler.
D=$(cd "$(dirname "$0")" && pwd); PY=${PY:-python3}; CC=${CC:-cc}; T=$(mktemp -d) || exit 1; bad=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
mkdir -p "$D/logs"
say() { if [ "$1" -eq 0 ]; then echo "$2: ok"; else echo "$2: FAIL"; bad=1; fi; }
for f in exact_toy density_count; do "$PY" -B "$D/programs/$f.py" > "$D/logs/$f.log" 2>&1; grep -q "^RESULT ok" "$D/logs/$f.log"; say $? $f; done
"$CC" -O3 -ffast-math -o "$T/shear_modulus" "$D/programs/shear_modulus.c" -lm; say $? "compile shear_modulus.c"
{ "$T/shear_modulus" 0.4 0.9 6 1 0 1500 400 121; "$T/shear_modulus" 1.44 0.9 6 1 0 400 400 111; } > "$T/short.log"
"$PY" -B "$D/programs/compare.py" "$T/short.log" "$D/logs/shear_modulus.log" > "$D/logs/short_run.log" 2>&1; grep -q "^RESULT ok" "$D/logs/short_run.log"; say $? "short simulation agrees with the table"
if [ "${FULL:-0}" = 1 ]; then sh "$D/programs/shear_modulus_runs.sh" "$T/shear_modulus" > "$D/logs/shear_modulus.log"; grep -q "^END" "$D/logs/shear_modulus.log"; say $? "all simulations"; fi
"$PY" -B "$D/programs/figure.py" "$D/logs/shear_modulus.log" "$T/figure1.pdf" > "$D/logs/figure.log" 2>&1; grep -q "^RESULT ok" "$D/logs/figure.log"; say $? figure
rm -f "$T/shear_modulus" "$T/short.log" "$T/figure1.pdf"; rmdir "$T"
if [ $bad -eq 0 ]; then echo "ALL PROGRAMS RAN AS EXPECTED (this does not verify the proofs)"; else echo "SOMETHING FAILED"; exit 1; fi
