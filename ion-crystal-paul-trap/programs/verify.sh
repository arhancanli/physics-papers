#!/bin/sh
# usage: sh verify.sh PYTHON [logs]   With "logs" the stored outputs are used: the tables are computed again from the stored cell lists (cover, times) and compared with the paper (about a minute).
# Without it everything is run again (about half an hour with four processes; C++ compiler needed). This tests the numbers of the paper only. It does not verify the proofs.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); D=$(mktemp -d)
if [ "$2" = logs ]; then cp "$HERE"/logs/* "$D"/; rm -f "$D"/table_?.log "$D"/twist.log; sh "$HERE/summary.sh" "$PY" "$D" || exit 1
  for f in table_A.log table_B.log twist.log; do cmp -s "$D/$f" "$HERE/logs/$f" || { echo "RESULT FAILED: $f differs from the stored one"; exit 1; }; done
else sh "$HERE/run_all.sh" "$PY" "$D" 4 || exit 1; fi
"$PY" -I -B "$HERE/compare.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
must_fail() { if "$PY" -I -B "$HERE/compare.py" "$1" $3 > /dev/null 2>&1; then echo "RESULT FAILED: $2 passed but must fail"; exit 1; else echo "$2 failed, as it must"; fi; }
# Control 1: one cell of program A taken out: the cover is not complete.
T=$(mktemp -d); cp "$D"/* "$T"/; f=$(ls "$T"/A2_0.txt* | head -1); case $f in *.gz) gzip -d "$f"; f=${f%.gz};; esac; sed '3d' "$f" > "$T/x"; mv "$T/x" "$f"; sh "$HERE/summary.sh" "$PY" "$T" > /dev/null; must_fail "$T" "control 1 (one box missing)"
# Control 2: the bands 1 and 2 of program B exchanged.
U=$(mktemp -d); cp "$D"/* "$U"/; sed -e 's/band 1 q 0.1 to 0.2 /band X /' -e 's/band 2 q 0.2 to 0.25 /band 1 q 0.1 to 0.2 /' -e 's/band X /band 2 q 0.2 to 0.25 /' "$D/table_B.log" > "$U/table_B.log"; must_fail "$U" "control 2 (two bands exchanged)"
# Control 3: a table of the paper with one time ten times longer.
W=$(mktemp -d); sed -e '/^0.10--0.20 & 12/s/cdot10^{\([0-9]\)/cdot10^{9\1/' "$HERE/../ion-crystal-paul-trap.tex" > "$W/p.tex"; must_fail "$D" "control 3 (a longer time in the paper)" "$W/p.tex"
echo "RESULT ALL PASSED"
