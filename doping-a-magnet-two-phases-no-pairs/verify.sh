#!/bin/sh
# Runs every check of the paper (some minutes, below 280 MB). Needs Python 3 with numpy and scipy.
# PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in constants constants_second "small kernel" "small ring" "small order" "small cubeS" "small cube"; do
  set -- $n; f="logs/$1${2:+_$2}.log"
  $RUN "$P" -B "$1.py" $2 > "$f" 2>&1 || bad=1
  echo "== $n"; cat "$f"; grep -q "^ALL OK" "$f" || bad=1; grep -qE "FAIL|Traceback" "$f" && bad=1
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
