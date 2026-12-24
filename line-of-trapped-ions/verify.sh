#!/bin/sh
# usage: sh verify.sh PYTHON WORKDIR [10]      PYTHON needs python-flint and numpy. About 10 minutes on one processor core; with the third argument 10 also N=10, about 20 minutes more. Logs go to WORKDIR/logs.
PY=${1:-python3}; W=${2:-./work}; H=$(cd "$(dirname "$0")" && pwd)/programs; mkdir -p "$W/logs"; W=$(cd "$W" && pwd); L=$W/logs; T=$H/window_table.txt; bad=0
CC="c++ -O3 -march=native -ffp-contract=off -std=c++17"; for f in covA winA covB winB; do $CC -o "$W/$f" "$H/$f.cpp" || exit 1; done
ok(){ name=$1; shift; "$@" > "$L/$name.log" 2>&1; r=$(grep '^RESULT' "$L/$name.log" | tail -1); echo "$name: $r"; case "$r" in *PASS) ;; *) bad=1; echo "   ^ NOT PASSED";; esac; }
no(){ name=$1; shift; "$@" > "$L/$name.log" 2>&1; r=$(grep '^RESULT' "$L/$name.log" | tail -1); case "$r" in *FAIL) echo "$name (control, must fail): fails";; *) bad=1; echo "$name: CONTROL DID NOT FAIL";; esac; }
echo "--- equidistant infinite chain: scalar conditions, window inequality"
ok scalarA "$PY" -I -B "$H/scalarA.py" "$T"; ok scalarB "$PY" -I -B "$H/scalarB.py" "$T"
ok winA_cube "$W/winA" "$T" 0.000030517578125 B; ok winB_cube "$PY" -I -B "$H/winlocalB.py" "$T"
ok winA_outside "$W/winA" "$T" 0.000030517578125 A; ok winB_outside "$W/winB" "$T"
echo "--- N = 3 to 9"
while read N r C; do [ -n "$N" ] || continue; ok covA_$N "$W/covA" $N $r $C f; ok localB_$N "$PY" -I -B "$H/localB.py" $N "$W/loc_$N.txt"; ok covB_$N "$W/covB" "$W/loc_$N.txt"; done <<X
3 0.0025 35
4 0.0015 45
5 0.0012 60
6 0.0010 80
7 0.0009 95
8 0.0008 115
9 0.0006 140
$([ "$3" = 10 ] && echo "10 0.0005 170")
X
echo "--- controls that must fail: too small a, forgotten strips, a forgotten box, changed tables"
for N in 3 4 5 6; do set -- $(echo "3 0.0025 35 4 0.0015 45 5 0.0012 60 6 0.0010 80" | cut -d' ' -f$((3*N-8))-$((3*N-6))); no control_covA_small_a_$N "$W/covA" $1 $2 $3 f acut=0.001; no control_covA_strips_$N "$W/covA" $1 $2 $3 f badsplit; no control_covB_small_a_$N "$W/covB" "$W/loc_$N.txt" acut=0.001; no control_covB_box_$N "$W/covB" "$W/loc_$N.txt" drop=20; done
no control_winA_outside "$W/winA" "$H/control_table_1.txt" 0.000030517578125 A; no control_winB_outside "$W/winB" "$H/control_table_1.txt"
no control_winA_cube "$W/winA" "$H/control_table_2.txt" 0.000030517578125 B; no control_winB_cube "$PY" -I -B "$H/winlocalB.py" "$H/control_table_2.txt"
[ $bad = 0 ] && echo "RESULT verify PASS" || echo "RESULT verify FAIL"
