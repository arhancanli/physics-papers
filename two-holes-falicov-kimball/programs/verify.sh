#!/bin/sh
# sh programs/verify.sh STAGE [python3] [c++]   in the release folder. Results: programs/out (or $OUT). Last line: ALL RUNS PASSED (STAGE) or FAILED.
# range K / value K: only line K of ranges.txt / second_values.txt, for example  sh programs/verify.sh range 3
# STAGE: tables | certificate | second | more | controls | tests | search | quick (tables, certificate at six places, controls) | full (all of them)
ST=${1:-quick}; case $ST in range|value) K=$2; shift;; esac; PY=${2:-python3}; CXX=${3:-c++}; HERE=$(cd "$(dirname "$0")" && pwd); REL=$(dirname "$HERE"); O=${OUT:-$HERE/out}; mkdir -p "$O"; export OUT="$O"
BIN="$O/bin"; TAB="$REL/tables"; mkdir -p "$BIN"; BAD=0; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
fail(){ echo "NOT OK: $1"; BAD=1; }
want(){ n=$1; shift; "$@" < /dev/null > "$O/$n.log" 2>&1; r=$?; l=$(grep RESULT "$O/$n.log" | tail -1); echo "$n: ${l:-no result} (exit $r)"; { [ $r -eq 0 ] && echo "$l" | grep -q "RESULT.*\(OK\|CERTIFIED\|done\|violations 0\)" && ! echo "$l" | grep -q "NOT\|FAIL"; } || fail "$n"; }
refuse(){ n=$1; shift; "$@" < /dev/null > "$O/$n.log" 2>&1; r=$?; if [ $r -ne 0 ] && grep -q "FAIL\|NOT" "$O/$n.log" && ! grep -q Traceback "$O/$n.log"; then echo "$n: refused, as it must be"; else fail "control $n was not refused"; fi; }
for p in shapes clusters second; do $CXX -O2 -std=c++17 -o "$BIN/$p" "$HERE/$p.cpp" || fail "compiler"; done
C="$PY -B $HERE/certificate.py $BIN $TAB"; S="$PY -B $HERE/second.py $BIN $O/second_G.txt"
second_G(){ [ -s "$O/second_G.txt" ] && grep -q "RESULT G done" "$O/second_G.txt" || "$BIN/second" G 41 > "$O/second_G.txt" 2>/dev/null; }
tables(){ want shapes_G "$BIN/shapes" G 40; grep '^[0-9]' "$O/shapes_G.log" > "$O/G.txt"; cmp "$O/G.txt" "$TAB/G.txt" && echo "table G: identical" || fail "table G"
  "$BIN/shapes" T < "$TAB/T.in" > "$O/shapes_T.log"; tail -1 "$O/shapes_T.log"; grep '^[0-9]' "$O/shapes_T.log" | cut -d' ' -f1,2 > "$O/T.txt"; cmp "$O/T.txt" "$TAB/T.txt" && echo "table T: identical" || fail "table T"
  second_G; want second_animals "$BIN/second" A 12 "$O/second_G.txt"
  if awk 'NR==FNR{if($1+0>0)g[$1]=$2;next} $1+0>0&&$1<=40{d=$2*1e-12-g[$1]; if(d<-1e-9||d>1e-6)b=1; n++} END{exit !(n==40&&!b)}' "$O/second_G.txt" "$TAB/G.txt"; then echo "table G against program 2: equal to 1e-6, 40 lines"; else fail "table G against program 2"; fi; }
line(){ [ -n "$K" ] && sed -n "${K}p" "$1" || cat "$1"; }
certificate(){ line "$HERE/ranges.txt" > "$O/ranges.tmp"; [ -s "$O/ranges.tmp" ] || fail "no such line"; while read a b h d; do want "certificate_${a}_$b" $C $a $b $h $d; done < "$O/ranges.tmp"; rm "$O/ranges.tmp"; }
second(){ second_G; line "$HERE/second_values.txt" > "$O/values.tmp"; [ -s "$O/values.tmp" ] || fail "no such line"; while read u d p q; do want "second_$u" $S $u $d $p $q; done < "$O/values.tmp"; rm "$O/values.tmp"; }
more(){ while read a b l h; do g="$O/certificate_$l.log"; [ -s "$g" ] || g="$REL/logs/certificate_$l.log"; want "more_$l" $PY -B "$HERE/more.py" "$g" $a $b $h; done < "$HERE/more_ranges.txt"; }
search(){ want many $PY -B "$HERE/many.py" 7,8.5,12,20,40 8; want search_two_holes $PY -B "$HERE/many.py" 7,7.5,8,9,10,11,12,13,14,15,16,18,20,22,24,27,30,34,38,42,46,50 4; }
controls(){ refuse control_surplus_too_large $C 12 12.05 .05 .13; refuse control_worse_patch $C 12 12.05 .05 .08 worse; refuse control_half_constant $C 12 12.05 .05 .08 noshape; refuse control_no_push $C 7.4 7.425 .025 .02 nopush
  mkdir -p "$O/damaged"; awk '{print $1,($1==16?$2-1000000000:$2)}' "$TAB/G.txt" > "$O/damaged/G.txt"; if cmp -s "$O/G.txt" "$O/damaged/G.txt" || [ ! -s "$O/G.txt" ]; then fail "control damaged table"; else echo "control_damaged_table: refused, as it must be (differs from the recomputed one)"; fi
  second_G; refuse control_second_too_large $S 12 .14 3 2; }
quick(){ for x in "7 7.01 .01" "7.4 7.425 .025" "9 9.05 .05" "11 11.05 .05" "20 20.1 .1" "49.8 50 .2"; do set -- $x; d=$(awk -v u=$1 '$1<=u&&u<$2{print $4;exit}' "$HERE/ranges.txt"); want "certificate_$1_$2" $C $1 $2 $3 $d; done; }
case $ST in tables) tables;; range|certificate) certificate;; value|second) second;; more) more;; controls) [ -s "$O/G.txt" ] || tables; controls;; tests) want tests $PY -B "$HERE/tests.py" "$BIN" "$TAB";; search) search;;
 quick) tables; quick; controls;; full) tables; certificate; more; second; controls; want tests $PY -B "$HERE/tests.py" "$BIN" "$TAB"; search;; *) fail "unknown stage";; esac
[ $BAD -eq 0 ] && echo "ALL RUNS PASSED ($ST${K:+ $K})" || { echo "FAILED"; exit 1; }
