#!/bin/sh
# Runs behind the table in the last section of the paper (one thread, about six minutes, under 10 MB).
# Usage: sh run_charge_gas.sh [folder for the compiled program]
here=$(cd "$(dirname "$0")" && pwd); out=${1:-/tmp}
cc -O3 -o "$out/charge_gas" "$here/charge_gas.c" -lm || exit 1
for a in 0.5 0.7 1.4 2; do "$out/charge_gas" $a 1 0.05 2048 0.5 40000 1; done      # E_J/E_C = 0.4, the table
for s in 0 1; do "$out/charge_gas" 0.7 1 0.5 256 0.5 200000 $s; done               # E_J/E_C = 4, the warning
echo RESULT DONE
