#!/bin/sh
# control_check.sh OUT : the checker must refuse damaged logs (run after run.sh OUT b). Works on copies in OUT/dam.
cd "$(dirname "$0")"; O=$1; PY=${PY:-python3}; D="$O/dam"; mkdir -p "$D"; f="$D/b_13.txt"; q(){ $PY -I check.py 0.4 0.25 0.333 "$D"/b_*.txt | cut -c1-110; }
cp "$O"/b_*.txt "$D"; echo "undamaged: $(q)"; n=$(grep -n '^L 6' "$f" | head -1 | cut -d: -f1)
sed "${n}d" "$O/b_13.txt" > "$f"; echo "one leaf removed: $(q)"
sed "${n}s/^L 6/L 3/" "$O/b_13.txt" > "$f"; echo "one verdict changed: $(q)"
awk -v n=$n 'NR==n{$7="-1e-9"}{print}' "$O/b_13.txt" > "$f"; echo "M lower bound negative in one leaf: $(q)"
cp "$O/b_13.txt" "$f"; mv "$D/b_20.txt" "$D/x"; echo "one part missing: $(q)"; mv "$D/x" "$D/b_20.txt"
echo "wider doping interval claimed: $($PY -I check.py 0.4 0.24 0.333 "$D"/b_*.txt | cut -c1-110)"
rm "$D"/b_*.txt; rmdir "$D"
