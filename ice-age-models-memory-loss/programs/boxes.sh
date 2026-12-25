#!/bin/sh
# all boxes of one program. usage: boxes.sh PROGRAM PREFIX K0 M T0 T1 rho eta Lp depth LOGFILE [NPART [JOBS]]
B=$1; P=$2; K=$3; M=$4; T0=$5; T1=$6; R=$7; E=$8; L=$9; shift 9; D=$1; LOG=$2; NP=${3:-32}; J=${4:-4}
rm -f "$LOG".part.*; export NPART=$NP
seq 0 $((NP-1)) | xargs -P "$J" -I{} sh -c 'PART={} "$0" "$@" 2>&1 | grep "RESULT boxes\|FAIL" > "'"$LOG"'.part.{}"' "$B" "$P" "$K" "$M" "$T0" "$T1" "$R" "$E" "$L" "$D"
cat "$LOG".part.* | sort -t' ' -k4n > "$LOG"; rm -f "$LOG".part.*
awk '/RESULT boxes part/{n++; for(i=1;i<=NF;i++){if($i=="volume"){k++; if(k%2==1)a+=$(i+1); else b+=$(i+1)} if($i=="runs")r+=$(i+1)}} END{printf "RESULT %s all parts %d of '"$NP"', depth '"$D"', volume in the trap %.6f, undecided %.6f, sum %.6f, runs %d\n",(n=='"$NP"'&&a+b>0.999999)?"PASS":"FAIL",n,a,b,a+b,r}' "$LOG" >> "$LOG"; tail -1 "$LOG"
