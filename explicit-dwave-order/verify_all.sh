#!/bin/sh
# Runs both certificates, the refused inputs and the test.  usage: sh verify_all.sh [python]
# Last line "ALL VERIFIED" and exit status 0 only if every step ended as expected; an input that must be refused counts only if it is refused for the stated reason.
cd "$(dirname "$0")/programs" || exit 1
PY="${1:-python3}"
OUT="${OUT:-$(mktemp -d)}"; mkdir -p "$OUT" || exit 1
if ! "$PY" -I -B -c "import flint, numpy, scipy" 2>/dev/null; then
  echo "FAILED: '$PY' cannot start or a module of requirements.txt is missing"; echo "NOT VERIFIED"; exit 1
fi
bad=0
step() {   # step <log> <expected exit status> <text that must occur> <program and arguments>
  log="$1"; want="$2"; text="$3"; shift 3
  "$PY" -I -B "$@" >"$OUT/$log" 2>&1; got=$?
  if [ "$got" -eq "$want" ] && grep -q "$text" "$OUT/$log" && ! grep -q "Traceback" "$OUT/$log"; then
    echo "ok      $* : $(grep "$text" "$OUT/$log" | tail -1 | cut -c1-140)"
  else echo "FAILED  $* (exit status $got, expected $want); see $OUT/$log"; bad=1; fi
}
step a.log 0 "RESULT program A: all 7 cases proved" certificate_a.py
step b.log 0 "RESULT program B: all 7 cases proved" certificate_b.py
step b_budget.log 0 "RESULT program B: budget printed" certificate_b.py --budget
step c_unit.log 0 "RESULT unit: all numbers of one plaquette enclosed" unit_enclosures.py
step c.log 0 "RESULT program C: all cases proved in ball arithmetic" certificate_c.py
step c_compare.log 0 "RESULT compare: every pad is valid" compare_pads.py
step c_coupling.log 2 "RESULT program C: NOT proved" certificate_c.py --case 1100 0 9 10
step c_temperature.log 2 "RESULT program C: NOT proved" certificate_c.py --case 2000 1 9 18
step c_window.log 2 "RESULT program C: NOT proved" certificate_c.py --case 1500 0 3 4
step c_range.log 2 "REFUSED: V_c-V leaves the window" certificate_c.py --case 1000 0 9 18
step a_coupling.log 2 "REFUSED: F=-.* is not positive" certificate_a.py --case 1100 0 9 10
step b_coupling.log 2 "REFUSED: F=-.* is not positive" certificate_b.py --case 1100 0 9 10
step a_temperature.log 2 "REFUSED: F=-.* is not positive" certificate_a.py --case 2000 1 9 18
step b_temperature.log 2 "REFUSED: F=-.* is not positive" certificate_b.py --case 2000 1 9 18
step a_window.log 2 "REFUSED: F=-.* is not positive" certificate_a.py --case 1500 0 3 4
step b_window.log 2 "REFUSED: F=-.* is not positive" certificate_b.py --case 1500 0 3 4
step a_range.log 2 "REFUSED: V_c-V up to 1.80e-05 lies outside" certificate_a.py --case 1000 0 9 18
step b_range.log 2 "REFUSED: V_c-V up to 1.80e-05 lies outside" certificate_b.py --case 1000 0 9 18
step a_uncoupled.log 2 "REFUSED: the lowest levels with N=2, 4, 6 are not equal" certificate_a.py --uncoupled
step b_uncoupled.log 2 "REFUSED: the lowest levels with N=2, 4, 6 are not equal" certificate_b.py --uncoupled
step a_two_plaquettes_per_block.log 2 "REFUSED: F=-.* is not positive" certificate_a.py --plaquettes 2 --case 1500 0 9 18
step test.log 0 "RESULT test: levels agree" test_two_plaquettes.py
step test_equal_sites.log 2 "REFUSED: the levels do not follow the second-order formula" test_two_plaquettes.py --equal-sites
if [ "$bad" -eq 0 ]; then echo "ALL VERIFIED"; else echo "NOT VERIFIED"; exit 1; fi
