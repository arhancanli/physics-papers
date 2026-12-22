#!/bin/sh
# usage: sh verify_all.sh [python] [parts at a time, default 1] [small|rerun31]
# Every part is independent and writes out/NAME.log. If the script is stopped, start it again: finished parts are kept as long as
# the programs are unchanged. "small" leaves out the four large runs (1 GB of memory each) and the final comparison of the digits.
# "rerun31" repeats only the two runs with N = 31 (3.7 GB of memory each, exact integers, with the overflow test).
# The names control_... are wrong inputs that must be refused. Last line: ALL VERIFIED (or SMALL PARTS VERIFIED).
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; JOBS="${2:-1}"; export PY OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2

if [ "$3" = part ]; then
  n=$4; T=out/$n.tmp; U="$PY -IB upper.py"; want=0; key=$(cat ./*.py ./*.cpp columns.json n31_runs.txt | cksum)
  case $n in control_*) want=1 ;; esac
  if [ "$(cat "out/$n.done" 2>/dev/null)" = "$key" ] && cmp -s "out/$n.log" "logs/$n.log"; then echo "$n: ok (finished before)"; exit 0; fi
  rm -f "out/$n.done"; t0=$(date +%s)
  run() { case $n in
    definitions|trace|square|fourcover|fourcover_b|fourcover_random) "$PY" -IB "$n.py" ;;
    lower_a_H) "$PY" -IB lower_a.py out/bin/lower_a "$T" H 4,8,12,16,19,20 ;;
    lower_a_C) "$PY" -IB lower_a.py out/bin/lower_a "$T" C 4,8,12,16,20 ;;
    lower_b_H) "$PY" -IB lower_b.py out/bin/lower_b "$T" H 4,8,12,16,19,20 ;;
    lower_b_C) "$PY" -IB lower_b.py out/bin/lower_b "$T" C 4,8,12,16,20 ;;
    upper_a_H) $U a out/bin/upper_a "$T" H 3,14,1 12 9 1.5109874 ;;
    upper_a_C) $U a out/bin/upper_a "$T" C 4,5,28 24 9 1.5107897 ;;
    upper_b_H) $U b out/bin/upper_b "$T" H 3,14,1 12 9 1.5109874 ;;
    upper_b_C) $U b out/bin/upper_b "$T" C 4,5,28 24 13 1.5107897 ;;
    table_a|table_b) x=${n#table_}
      $U $x out/bin/upper_$x "$T" H 2,7,1 12 14 1.5173000 && $U $x out/bin/upper_$x "$T" H 2,10,1 12 12 1.5134500 &&
      $U $x out/bin/upper_$x "$T" H 3,12,1 12 12 1.5122900 && $U $x out/bin/upper_$x "$T" C 3,4,14 24 14 1.5170200 &&
      $U $x out/bin/upper_$x "$T" C 3,4,20 24 12 1.5130000 && $U $x out/bin/upper_$x "$T" C 4,5,24 24 12 1.5117100 ;;
    table_c) "$PY" -IB upper_c.py out/bin/upper_c "$T" H:2,7,1:12 H:2,10,1:12 C:3,4,14:24 C:3,4,20:24 ;;
    n31) "$PY" -IB n31.py ;;
    control_n31) "$PY" -IB n31.py shift ;;
    control_columns_a_H) "$PY" -IB lower_a.py out/bin/lower_a "$T" H 8 both ;;
    control_columns_a_C) "$PY" -IB lower_a.py out/bin/lower_a "$T" C 8 both ;;
    control_columns_b_H) "$PY" -IB lower_b.py out/bin/lower_b "$T" H 8 both ;;
    control_columns_b_C) "$PY" -IB lower_b.py out/bin/lower_b "$T" C 8 both ;;
    control_sector_a) $U a out/bin/upper_a "$T" C 3,4,14 24 14 1.5170200 sector=6 ;;
    control_sector_b) $U b out/bin/upper_b "$T" H 2,7,1 12 14 1.5173000 6 ;;
    control_entry) $U a out/bin/upper_a "$T" C 3,4,14 24 14 1.5170200 double ;;
    control_overflow) $U a out/bin/upper_a "$T" C 3,4,14 24 14 1.5170200 start=40 ;;
    control_trace) "$PY" -IB trace.py wrong ;;
    table) "$PY" -IB table.py out ;;
    control_table) "$PY" -IB table.py out shift ;;
    digits) "$PY" -IB digits.py out ;;
    control_digits) "$PY" -IB digits.py out shift ;;
    *) echo "unknown part"; false ;;
  esac; }
  run > "out/$n.log" 2> "out/$n.err"; code=$?; rm -f "$T"; t=$(($(date +%s)-t0)); v=ok
  if [ $want = 0 ]; then { [ $code = 0 ] && grep -q '^RESULT' "out/$n.log"; } || v="FAILED (exit $code)"
  else { [ $code = 1 ] && grep -q '^REFUSED' "out/$n.log"; } || v="CONTROL NOT REFUSED (exit $code)"; fi
  [ "$v" = ok ] && { cmp -s "out/$n.log" "logs/$n.log" || v="OUTPUT DIFFERS from logs/$n.log"; }
  [ "$v" = ok ] && { echo "$key" > "out/$n.done"; rm -f "out/$n.err"; [ $want = 1 ] && v="ok, refused as it must be"; }
  echo "$n: $v ($t s)"; case $v in ok*) exit 0 ;; *) exit 1 ;; esac
fi

mkdir -p out/bin
for f in lower_a lower_b upper_a upper_b upper_c; do
  if [ ! -x out/bin/$f ] || [ $f.cpp -nt out/bin/$f ]; then ${CXX:-c++} -O3 -std=c++17 -pthread -o out/bin/$f $f.cpp || { echo "compilation failed"; exit 1; }; fi
done
small="definitions trace square fourcover fourcover_b fourcover_random lower_a_H lower_a_C lower_b_H lower_b_C table_a table_b table_c n31 control_n31 control_trace control_columns_a_H control_columns_a_C
control_columns_b_H control_columns_b_C control_sector_a control_sector_b control_entry control_overflow"
large="upper_a_H upper_a_C upper_b_H upper_b_C"
go() { printf '%s\n' $1 | xargs -P "$2" -I{} sh verify_all.sh "$PY" 1 part {}; }
if [ "$3" = rerun31 ]; then
  while read -r l h m claim p q top; do case $l in H) j=8 ;; C) j=9 ;; *) continue ;; esac
    "$PY" -IB upper.py a out/bin/upper_a out/n31.tmp "$l" "$h" "$m" $j "$claim" | tee out/n31_$l.log
    grep -q "| $p/$q over 48 oxygens, largest entry $top," out/n31_$l.log || { echo "DIFFERS from n31_runs.txt"; exit 1; }
  done < n31_runs.txt; echo "BOTH RUNS WITH N = 31 REPRODUCED"; exit 0
fi
if [ "$3" = small ]; then go "$small" "$JOBS" && go "table control_table" 1 && echo "SMALL PARTS VERIFIED" && exit 0; echo "SOMETHING FAILED"; exit 1; fi
if go "$small $large" "$JOBS" && go "table control_table digits control_digits" 1; then echo "ALL VERIFIED"; else echo "SOMETHING FAILED"; exit 1; fi
