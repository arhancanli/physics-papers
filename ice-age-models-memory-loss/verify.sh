#!/bin/sh
# Runs all programs again and compares the results. PY selects the Python interpreter, CC and CXX the compilers, JOBS the number of processes, DEPTH the number of halvings (18: about 10 minutes of
# computing time for the boxes; the paper quotes also 21 and 24). The logs of the paper in logs/ are not touched; new logs are written to WORK (default: a new folder in /tmp).
R=$(cd "$(dirname "$0")" && pwd); P=$R/programs; PY=${PY:-python3}; CC=${CC:-cc}; CXX=${CXX:-c++}; JOBS=${JOBS:-4}; DEPTH=${DEPTH:-18}; W=${WORK:-$(mktemp -d /tmp/memory-loss.XXXXXX)}; mkdir -p "$W/logs"; cd "$W" || exit 1; bad=0
need() { if grep -q "$2" "$W/logs/$1" 2>/dev/null; then echo "$1: ok"; else echo "$1: FAIL"; bad=1; fi; }
sh "$P/get_table.sh" "$W" > logs/table.log 2>&1; need table.log "RESULT table PASS"; T=$W/INSOLN.LA2004.BTL.ASC.gz
$CC -O2 -ffp-contract=off -o relay1 "$P/relay1.c" -lm && $CXX -std=c++17 -O2 -ffp-contract=off -o relay2 "$P/relay2.cpp" && $CC -O2 -ffp-contract=off -o paced1 "$P/paced1.c" -lm || exit 1
"$PY" -B "$P/prepare1.py" "$T" "$W/r1" 4000 32 > logs/prepare1.log; "$PY" -B "$P/prepare2.py" "$T" "$W/r2" 4000 20 > logs/prepare2.log
"$PY" -B "$P/compare_tables.py" "$W/r1" 32 "$W/r2" 20 > logs/compare_tables.log; need compare_tables.log "RESULT tables PASS"
A1="$W/r1 4000 32"; A2="$W/r2 4000 20"; B="0.01 5e-5 3e-4"; export CENTRE=0.2353,0.0698,0.0005
./relay1 $A1 2140 1440 $B -1 > logs/relay1_trap.log; need relay1_trap.log "RESULT trap PASS, 19 onsets"; ./relay2 $A2 2140 1440 $B -1 > logs/relay2_trap.log; need relay2_trap.log "RESULT trap PASS, 19 onsets"
sh "$P/boxes.sh" ./relay1 $A1 2140 1440 $B "$DEPTH" "$W/logs/boxes1_depth$DEPTH.log" 64 "$JOBS"; need boxes1_depth$DEPTH.log "RESULT PASS all parts 64 of 64"
sh "$P/boxes.sh" ./relay2 $A2 2140 1440 $B "$DEPTH" "$W/logs/boxes2_depth$DEPTH.log" 64 "$JOBS"; need boxes2_depth$DEPTH.log "RESULT PASS all parts 64 of 64"
unset CENTRE
for v in 1 2; do eval "A=\$A$v"; ./relay$v $A 2140 1440 1e-6 0 0 -1 > logs/control${v}_forced.log; NOFORCE=-0.05 ./relay$v $A 2140 1440 1e-6 0 0 -1 > logs/control${v}_unforced.log; done; need control1_forced.log "RESULT trap PASS, 19"; need control1_unforced.log "RESULT trap PASS, 11"
for v in 1 2; do eval "A=\$A$v"; NOFORCE=-0.05 ./relay$v $A 2140 1440 0.001 0 0 -1 > logs/control${v}_unforced_wide.log; need control${v}_unforced_wide.log "RESULT trap FAIL"; done   # these two runs must fail
export CENTRE=0.2353,0.0698,0.0005; for v in 1 2; do eval "A=\$A$v"; for t in 1840 2000 2140 2200 2440; do ./relay$v $A $t 1440 $B 15 | tail -1 | sed "s/^/program $v, start $t ka: /"; done; done > logs/start_ages.log; unset CENTRE; need start_ages.log "program 2, start 2440 ka: RESULT boxes"
"$PY" -B "$P/prepare1.py" "$T" "$W/c1" 4000 32 y=0.4 a=0.4 > logs/variant_prepare1.log; "$PY" -B "$P/prepare2.py" "$T" "$W/c2" 4000 20 y=0.4 a=0.4 > logs/variant_prepare2.log
./relay1 $W/c1 4000 32 2140 1040 0.003 0 0 -1 > logs/variant1_trap.log; need variant1_trap.log "RESULT trap PASS, 10"; ./relay2 $W/c2 4000 20 2140 1040 0.003 0 0 -1 > logs/variant2_trap.log; need variant2_trap.log "RESULT trap PASS, 10"
"$PY" -B "$P/paced1_table.py" "$T" "$W/f20" 2000 32 > logs/paced1_table.log; need paced1_table.log "RESULT table for program 1"
V0LO=-10 V0HI=18 DEPTH=22 ./paced1 "$W/f20.bin" 2000 32 2000 0.0048 0.0168 8.955 9.045 0 29.85 30.15 0 11.94 12.06 0 -0.005 0.005 0 4.975 5.025 0 > logs/paced1.log; need paced1.log "RESULT PASS"
"$PY" -B "$P/paced1_table.py" "$T" "$W/f50" 50990 32 > logs/paced1_all_table.log; need paced1_all_table.log "RESULT table for program 1"
V0LO=0 V0HI=10 DEPTH=22 ./paced1 "$W/f50.bin" 50990 32 2000 0.0048 0.0168 8.955 9.045 0 29.85 30.15 0 11.94 12.06 0 -0.005 0.005 0 4.975 5.025 0 > logs/paced1_all.log; need paced1_all.log "RESULT PASS"; rm -f "$W/f50.bin"
seq 0 15 | xargs -P "$JOBS" -I{} sh -c 'ETA=0.0048 LIP=0.0168 "$0" -B "$1" "$2" 8.955 9.045 29.85 30.15 11.94 12.06 -0.005 0.005 4.975 5.025 4 18 {} 16 > "$3/paced2_{}.log" 2>&1' "$PY" "$P/paced2.py" "$T" "$W/logs"
for i in $(seq 0 15); do need paced2_$i.log "RESULT PASS cells ok [0-9]* bad 0"; done
"$PY" -B "$P/paced2_start.py" "$T" > logs/paced2_start.log; need paced2_start.log "PASS$"
"$PY" -B "$P/prepare1.py" "$T" "$W/g1" 4000 32 ga=0.7 > /dev/null; "$PY" -B "$P/prepare1.py" "$T" "$W/y1" 4000 32 y=0.4 > /dev/null; "$PY" -B "$P/variants.py" 4000 32 "$W/r1=published" "$W/c1=y=a=0.4" "$W/y1=y=0.4" "$W/g1=gamma=0.7" > logs/variants.log; need variants.log "RESULT variants ok"
"$PY" -B "$P/float_check.py" "$T" "$W/r1" 4000 32 "$W/fig.npz" > logs/float_check.log; need float_check.log "RESULT float check ok"; "$PY" -B "$P/figure.py" "$W/fig.npz" "$W/figure1.pdf"
"$PY" -B "$P/collect.py" "$W/logs" "$W/numbers.tex" > logs/collect.log; need collect.log "RESULT collect PASS"
"$PY" -B "$P/sampling.py" "$T" "$W/r1" 4000 32 "$W/logs/collect.log" > logs/sampling.log; need sampling.log "RESULT sampling ok"
echo "new logs, table, figure: $W"; if [ $bad -eq 0 ]; then echo "ALL PROGRAMS PASSED"; else echo "SOMETHING FAILED"; exit 1; fi
