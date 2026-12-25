#!/bin/sh
# Runs every program and writes the logs into the folder given as second argument (default: logs).  usage: sh run_all.sh python3 [folder]
P=${1:-python3}; D=$(cd "$(dirname "$0")" && pwd); O=${2:-$D/logs}; mkdir -p "$O"
r() { # a program that refuses to start on a busy computer (exit code 75) is tried again after a minute, at most 30 times
  o=$1; n=$2; shift 2; i=0
  while :; do
    "$P" -I -B "$D/$n.py" "$@" > "$O/$o.log" 2>&1; c=$?
    [ $c -eq 75 ] && [ $i -lt 30 ] || break
    i=$((i+1)); sleep 60
  done
  [ $c -eq 0 ] || { tail -3 "$O/$o.log"; echo "RESULT FAILED $o"; exit 1; }; echo "ran $o"; }
r a1_static a1_static
r a2_constants a2_constants
r a3_bound_check a3_bound_check 2 25
r a4_inequalities a4_inequalities
r a5_scaling a5_scaling
r a6_threshold a6_threshold
r a7_finite_path a7_finite_path
r a8_directions a8_directions
r a9_total_loss a9_total_loss
r a10_numbers a10_numbers
r b1_real_space b1_real_space
for t in t1 t2 t3 t5 t7; do r b2_contour_$t b2_contour $t; done
r b3_ewald_table b3_ewald_table
r b4_ewald_numbers b4_ewald_numbers
r b5_ewald_directions b5_ewald_directions
r b6_ewald_photons b6_ewald_photons
r b7_ewald_dark b7_ewald_dark
r figure figure data
echo "RESULT all programs ran, outputs in $O"
