#!/bin/sh
# sh verify.sh PYTHON : runs the programs and compares all numbers with logs/ (3 per cent or .003)
P=${1:-python3}; D=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); ok=0
"$P" -B "$D/programs/bounds.py" > "$T/bounds.log" 2>/dev/null || ok=1
"$P" -B "$D/programs/dirty.py" > "$T/dirty.log" 2>/dev/null || ok=1
"$P" -B "$D/programs/ceilings.py" "$D/points" "$D/points" > "$T/ceilings.log" 2>/dev/null || ok=1
"$P" -B "$D/programs/second.py" "$D/points" > "$T/second.log" 2>/dev/null || ok=1
for n in bounds dirty ceilings second; do "$P" -B "$D/programs/compare.py" "$D/logs/$n.log" "$T/$n.log" || ok=1; done
rm -r "$T"; [ $ok = 0 ] && echo "ALL AGREE" || { echo "DIFFERENCE"; exit 1; }
