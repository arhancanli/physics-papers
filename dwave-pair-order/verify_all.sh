#!/bin/sh
# Runs both certificates with their controls, the constants and the two floating-point tests.  usage: sh verify_all.sh [python]
# Last line "ALL VERIFIED" and exit status 0 only if every step ended as expected.
cd "$(dirname "$0")/programs" || exit 1
PY="${1:-python3}"
OUT="${OUT:-$(mktemp -d)}"; mkdir -p "$OUT" || exit 1
if ! "$PY" -I -B -c "import flint, numpy, scipy" 2>/dev/null; then
  echo "FAILED: '$PY' cannot start or a module of requirements.txt is missing"; exit 1
fi
bad=0
step() {   # step <log> <expected exit status> <text that must occur> <program and arguments>
  log="$1"; want="$2"; text="$3"; shift 3
  "$PY" -I -B "$@" >"$OUT/$log" 2>&1; got=$?
  if [ "$got" -eq "$want" ] && grep -q "$text" "$OUT/$log" && ! grep -q "Traceback" "$OUT/$log"; then
    echo "ok      $* : $(grep "$text" "$OUT/$log" | tail -1 | cut -c1-150)"
  else echo "FAILED  $* (exit status $got, expected $want); see $OUT/$log"; bad=1; fi
}
step block_a.log 0 "RESULT program A" block_a.py
step block_b.log 0 "RESULT program B" block_b.py
step block_a_V0.log 2 "REFUSED U=2 V=0" block_a.py 2 0
step block_b_V0.log 2 "REFUSED V=0" block_b.py 0
step block_a_U4.log 2 "REFUSED U=4" block_a.py 4 2
step block_a_U1.log 2 "REFUSED U=1" block_a.py 1 2
step constants.log 0 "RESULT constants: verified" constants.py
step two_blocks.log 0 "RESULT two blocks" two_blocks.py
step domination_test.log 0 "RESULT Gaussian domination" domination_test.py
if [ "$bad" -eq 0 ]; then echo "ALL VERIFIED"; else echo "NOT VERIFIED"; exit 1; fi
