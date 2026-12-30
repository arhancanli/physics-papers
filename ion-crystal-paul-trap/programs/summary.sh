#!/bin/sh
# usage: sh summary.sh PYTHON DIR    reads the cell lists in DIR, writes DIR/table_A.log, table_B.log (cover, times) and DIR/twist.log
PY=${1:-python3}; D=$2; H=$(cd "$(dirname "$0")" && pwd)
list() { ls "$D"/$1* | grep -E "\.txt(\.gz)?$"; }   # cell lists, also compressed
for p in A B; do { for x in "1 0.1 0.2" "2 0.2 0.25" "3 0.25 0.3" "4 0.3 0.4"; do set -- $x; for k in "0.0125 0.1" "0.0125 0.025" "0.025 0.05" "0.05 0.1"; do
 echo "== program $p band $1 q $2 to $3 kappa $k"; "$PY" -I -B "$H/evaluate.py" $2 $3 0.0125 0.1 $k -- $(list $p$1_); done; done
 echo "== program $p example"; "$PY" -I -B "$H/evaluate.py" 0.228 0.232 0.052 0.054 -- $(list ${p}ex); } > "$D/table_$p.log"; done
for p in A B; do echo "program $p: $("$PY" -I -B "$H/check_twist.py" 0.1 0.4 0.0125 0.09 0.04 "$D"/twist${p}_*.txt)"; done > "$D/twist.log"
grep -h FAIL "$D"/table_?.log "$D/twist.log" && { echo "RESULT summary FAIL"; exit 1; }; echo "RESULT summary OK"
