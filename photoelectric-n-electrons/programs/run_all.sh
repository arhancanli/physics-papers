#!/bin/sh
# Runs every program and writes the logs into the folder given as second argument (default: logs).  usage: sh run_all.sh python3 [folder]
P=${1:-python3}; D=$(cd "$(dirname "$0")" && pwd); O=${2:-$D/logs}; mkdir -p "$O"
r() { o=$1; n=$2; shift 2; "$P" -I -B "$D/$n.py" "$@" > "$O/$o.log" 2>&1 || { tail -3 "$O/$o.log"; echo "RESULT FAILED $o"; exit 1; }; echo "ran $o"; }
r a1_flux a1_flux
r a3_formula a3_formula -0.6,0.15 -0.5,0.15 -0.4,0.15 -0.3,0.15 -0.2,0.15 -0.1,0.15 0,0.15 0.1,0.15 0.2,0.15 0.3,0.15 0.4,0.15 0.45,0.15 0.5,0.15 0.6,0.15 0.7,0.15 0.8,0.15 0.9,0.15 1.0,0.15 1.1,0.15 1.2,0.15 1.3,0.15 1.4,0.15 1.5,0.15 1.6,0.15 1.7,0.15 1.8,0.15 1.9,0.15 2.0,0.15
r a2_dynamics a2_dynamics "csv=$O/lines.csv" -0.5,0.15,0.02 -0.3,0.15,0.02 0.2,0.15,0.02 0.45,0.15,0.04 0.45,0.15,0.02 0.45,0.15,0.01 0.8,0.15,0.02 1.2,0.15,0.02 1.6,0.15,0.02
r a4_calculus a4_calculus
r a5_boundary a5_boundary
r b1_kernels b1_kernels
r b3_units b3_units
r b2_golden b2_atom_ci 0.45,0.08,0.1,1,9,2,48 0.45,0.08,0.05,1,9,2,48 0.45,0.08,0.025,1,9,2,48
r b2_lines b2_atom_ci 1.145,0.08,0.025,1,9,2,48,L
r b2_photons b2_atom_ci 0.45,0.08,0.025,1,9,1,48 0.45,0.08,0.025,2,9,1,48 0.45,0.08,0.025,3,9,1,48
RR=20 ECUT=4 r b2_below b2_atom_ci -0.1545,0.025,0.05,1,9,1,75 -0.1545,0.025,0.05,2,9,1,75 -0.1545,0.025,0.025,2,9,1,75 -0.1545,0.025,0.0125,2,9,1,75
echo "RESULT all programs ran, outputs in $O"
