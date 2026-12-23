#!/bin/sh
# Runs both rigorous programs (with the refused cases) and the two floating-point tests.  usage: sh verify_all.sh [python]
# Last line "ALL VERIFIED" and exit status 0 only if every step ended as expected.
cd "$(dirname "$0")/programs" || exit 1
PY="${1:-python3}"
OUT="${OUT:-$(mktemp -d)}"; mkdir -p "$OUT" || exit 1
if ! "$PY" -I -B -c "import flint, mpmath, numpy, scipy" 2>/dev/null; then
  echo "FAILED: '$PY' cannot start or a module of requirements.txt is missing"; echo "NOT VERIFIED"; exit 1
fi
bad=0
step() {   # step <log> <expected exit status> <text that must occur> <number of times a second text must occur> <second text> <program and arguments>
  log="$1"; want="$2"; text="$3"; times="$4"; second="$5"; shift 5
  "$PY" -I -B "$@" >"$OUT/$log" 2>&1; got=$?
  n=$(grep -c "$second" "$OUT/$log")
  if [ "$got" -eq "$want" ] && grep -q "$text" "$OUT/$log" && [ "$n" -eq "$times" ] && ! grep -q "Traceback" "$OUT/$log"; then
    echo "ok      $* : $(grep "$text" "$OUT/$log" | tail -1 | cut -c1-150)"
  else echo "FAILED  $* (exit status $got, expected $want; '$second' $n times, expected $times); see $OUT/$log"; bad=1; fi
}
step chain_ball.log 0 "RESULT chain_ball OK, 21 cases" 7 "refused: True" chain_ball.py cases.json
step chain_interval.log 0 "RESULT chain_interval OK, 21 cases" 7 "refused: True" chain_interval.py cases.json
step chain_ball_false.log 1 "RESULT chain_ball FAILED" 1 "NOT OK" chain_ball.py cases_false.json
step chain_interval_false.log 1 "RESULT chain_interval FAILED" 1 "NOT OK" chain_interval.py cases_false.json
step tests_exact.log 0 "RESULT tests OK, violations 0" 0 "VIOLATED" tests_exact.py
step ring_test.log 0 "RESULT ring test OK" 0 "VIOLATED\|DIFFERENT" ring_test.py
if [ "$bad" -eq 0 ]; then echo "ALL VERIFIED"; else echo "NOT VERIFIED"; exit 1; fi
