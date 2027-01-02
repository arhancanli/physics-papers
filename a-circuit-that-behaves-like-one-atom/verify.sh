#!/bin/sh
# Compares the four programs with SHA256SUMS, then runs them one after the other (Python 3 with numpy and scipy, below 280 MB, about one minute). PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
if command -v sha256sum >/dev/null 2>&1; then S="sha256sum"; else S="shasum -a 256"; fi
for n in constants bounds fields plaquettes; do
 h=$($S "$n.py" 2>/dev/null | cut -d' ' -f1)
 grep -qx "${h:-none}  programs/$n.py" ../SHA256SUMS || { echo "$n.py differs from SHA256SUMS: FAILED"; bad=1; }
done
for n in constants bounds fields plaquettes; do
 echo "== $n"; $RUN "$P" -B "$n.py" > "logs/$n.log" 2>&1 || bad=1
 grep -nE "Traceback|Error|STOP|BAD" "logs/$n.log" && bad=1
 if grep -q "^ALL AS EXPECTED" "logs/$n.log"; then echo "passed"; else bad=1; echo "FAILED"; fi
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
