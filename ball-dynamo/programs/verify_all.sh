#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]     default: python3 and all parts.
# Every part is independent and can be interrupted: with the same OUT folder a new start skips statements that are already proved.
# Times: one thread or two, on a busy 2023 laptop; see README.md.
#   speed  p1-m1  p1-m0  p1-rest  p1-high  p1-controls  p1-controls-high  p2-m1  p2-m0  p2-m2m3  p2-rest  p2-high  p2-controls  p2-controls-high  cover     reference (checks the logs that came with the paper)
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- reference speed p1-m1 p1-m0 p1-rest p1-high p1-controls p1-controls-high p2-m1 p2-m0 p2-m2m3 p2-rest p2-high p2-controls p2-controls-high cover
OUT="${OUT:-${TMPDIR:-/tmp}/ball-dynamo}"; mkdir -p "$OUT" || exit 1; BAD=0
export OMP_NUM_THREADS="${THREADS:-1}" OPENBLAS_NUM_THREADS="${THREADS:-1}" VECLIB_MAXIMUM_THREADS="${THREADS:-1}" MKL_NUM_THREADS="${THREADS:-1}"
# only the output of THIS start counts (file NAME.now, afterwards appended to NAME.log), and the exit code must be 0
run() { n="$1"; shift; now="$OUT/$n.now"; [ -f "$now" ] && cat "$now" >> "$OUT/$n.log"; "$PY" -I -B "$@" > "$now" 2> "$OUT/$n.err"; rc=$?; cat "$now" >> "$OUT/$n.log"; last="$(tail -1 "$now")"; rm -f "$now"
  echo "$last"; if [ "$rc" != 0 ] || ! echo "$last" | grep -q '^RESULT .*OK$'; then echo "NOT OK: $n (exit code $rc)"; BAD=1; tail -3 "$OUT/$n.err"; fi; }
seq0() { i=$1; while [ "$i" -le "$2" ]; do printf '%s ' "$i"; i=$((i+1)); done; }
for part in "$@"; do case $part in
  reference)   run reference check_cover.py ../logs/program1.jsonl ../logs/program2.jsonl;;
  speed)       run speed flow_speed.py;;
  p1-m1)       run p1-m1 run_program1.py "$OUT/program1.jsonl" 1;;
  p1-m0)       run p1-m0 run_program1.py "$OUT/program1.jsonl" 0;;
  p1-rest)     run p1-rest run_program1.py "$OUT/program1.jsonl" $(seq0 2 51);;
  p1-high)     run p1-high run_program1.py "$OUT/program1.jsonl" high;;
  p1-controls) run p1-controls controls.py 1;;
  p1-controls-high) run p1-controls-high controls.py 1 high;;
  p2-m1)       run p2-m1 run_program2.py "$OUT/program2.jsonl" 1;;
  p2-m0)       run p2-m0 run_program2.py "$OUT/program2.jsonl" 0;;
  p2-m2m3)     run p2-m2m3 run_program2.py "$OUT/program2.jsonl" 2 3;;
  p2-rest)     run p2-rest run_program2.py "$OUT/program2.jsonl" $(seq0 4 51);;
  p2-high)     run p2-high run_program2.py "$OUT/program2.jsonl" high;;
  p2-controls) run p2-controls controls.py 2;;
  p2-controls-high) run p2-controls-high controls.py 2 high;;
  cover)       run cover check_cover.py "$OUT/program1.jsonl" "$OUT/program2.jsonl";;
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS"; else echo "RESULT verify_all FAIL"; exit 1; fi
