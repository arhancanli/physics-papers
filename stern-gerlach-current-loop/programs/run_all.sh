#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR   (every program writes OUTDIR/<name>.log; a program that fails stops the script).  Needs a C++17 compiler (c++).
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; BIN=$(mktemp -d)
"${CXX:-c++}" -O2 -std=c++17 -ffp-contract=off "$HERE/loop2.cpp" -o "$BIN/loop2" || { echo "RESULT FAILED: compiler"; exit 1; }
# A program that refuses because the computer is busy is started again after 20 seconds, at most 200 times.
run() { n=$1; shift; w=0
  until "$@" > "$OUT/$n.log" 2>&1; do
    if grep -q '^REFUSED: ' "$OUT/$n.log" && [ $w -lt 200 ]; then w=$((w+1)); sleep 20; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
  done; echo "done $n"; }
for n in ${ONLY:-field loop1_H loop1_Huniform loop1_107Ag loop1_109Ag loop1_controls loop2_H loop2_Huniform loop2_107Ag loop2_109Ag loop2_zero class tests}; do
  case $n in
    field) run $n "$PY" -I -B "$HERE/field_check.py" "$BIN/loop2";;
    loop1_*) run $n "$PY" -I -B "$HERE/loop1.py" "${n#loop1_}";;
    loop2_*) run $n "$BIN/loop2" "${n#loop2_}";;
    class) run $n "$PY" -I -B "$HERE/class_fields.py";;
    tests) run $n "$PY" -I -B "$HERE/tests.py";;
  esac
done
rm -r "$BIN"; echo "RESULT RUNS COMPLETE"
