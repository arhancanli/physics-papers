#!/bin/sh
# all masses 0.70..1.40: sequence.sh PROGRAM OUTDIR BOX    (five chains of cells; the cells overlap by 1e-6 of their width)
# start numbers (floating point; they do not matter for the proof): star of M=1 and star of M=1.315
Q=$1; D=$2; B=${3:-1e-8}; mkdir -p "$D"
U1="39.258603690897679 16.358532881578675 0.092738084362656042 -0.85849279637426068"
U2="39.62974468398543 16.596130931959316 0.1562606220479988 0.5976391364229592"
rm -f "$D"/seq_*.txt "$D"/seq_*.log
run(){ n=$1; shift; $Q 0.70 0.02 "$@" -rad .4 -p $B -o "$D/seq_$n.txt" > "$D/seq_$n.log" 2>&1; echo "$n $(grep -c 'CELL True' "$D/seq_$n.log") cells, $(tail -1 "$D/seq_$n.log")"; }
run a 1 0.005 $U1 -kind 0 -chain 0.70 &
run b 1.01 0.005 $U1 -kind 0 -chain 1.315 &
wait
run c 1.316 0.001 $U2 -kind 0 -chain 1.317 &
run d 1.31765 0.00065 $U2 -kind 0 -h0 1e-4 &
wait
# the onset lies in [1.31839635,1.31839637]: one cell of half width 2e-5 around it, below it a radiative centre, above it cells that grow like M-1.31839636
run e1 1.31833818 0.00003819 $U2 -kind 0 -h0 1e-4 &
( B=1e-8; run e2 1.31839636 0.00002 $U2 -kind 0 -h0 1e-5; run e3 1.31839636 0.0000001 $U2 -kind 0 -h0 5e-6 ) &
wait
run f 1.3184185822 0.0000022223 $U2 -kind 1 -geo 1.31839636 0.1 0.003 -chain 1.40 &
wait
echo "RESULT sequence done"
