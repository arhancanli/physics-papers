#!/bin/sh
# program B: the curve on [0.998,1.002] and, through the onset, on [1.3183,1.3225].  pieces.sh BINARY-FOLDER LOG-FOLDER [one|onset]
P=$1; L=$2; W=${3:-"one onset"}; mkdir -p "$L"
go(){ U=$(awk -v m="$1" '$1+0==m+0{print $2,$3,$4,$5}' points.txt); $P/pieces 0.70 0.02 $1 $U -curve $2 $3 -tol 1e-14 > "$L/curve_$4_$1_$2.log" 2>&1; tail -1 "$L/curve_$4_$1_$2.log"; }
case "$W" in *one*) go 1 0.998 2e-5 one; go 1 1.002 2e-5 one; python3 -I check_pieces.py "$L/curve_one_*.log" $P/star 0.02 0.998 1.002;; esac
case "$W" in *onset*) for q in "1.3183 1.31865" "1.31865 1.319" "1.319 1.3195" "1.3195 1.32" "1.32 1.3205" "1.3205 1.321" "1.321 1.3215" "1.3215 1.322" "1.322 1.3225"; do go ${q% *} ${q#* } 1.2e-5 onset; done; python3 -I check_pieces.py "$L/curve_onset_*.log" $P/star 0.02 1.3183 1.3225;; esac
