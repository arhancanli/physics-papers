#!/bin/sh
# Runs every check of the paper (a few minutes, below 280 MB). Needs Python 3 with numpy, scipy and mpmath.
# PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
# The number behind each name is the number of checks that must pass; with a check missing the result is FAILED.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for e in unit:29 mirror:14 twist:7 measure:34 table:16 cube:8; do
  n=${e%:*}; k=${e#*:}
  $RUN "$P" -B "$n.py" > "logs/$n.log" 2>&1 || bad=1
  echo "== $n"; cat "logs/$n.log"; grep -q "^ALL OK" "logs/$n.log" || bad=1; grep -qE "FAIL|Traceback" "logs/$n.log" && bad=1
  c=$(grep -c "^PASS" "logs/$n.log"); [ "$c" -eq "$k" ] || { echo "$n: $c checks passed, $k expected"; bad=1; }
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
