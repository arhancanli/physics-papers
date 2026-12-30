#!/bin/sh
# verify.sh quick|full [python]     repeats the calculations; the last line must be RESULT ALL PASSED
# quick: tests, control, coverage from the stored outputs, a sample of the runs (a few minutes, below 100 MB)
# full : all certified runs, all trial states, all nodes of the ring of 12 sites (hours, below 700 MB); "full14" adds the ring of 14 sites
MODE=${1:-quick}; PY=${2:-python3}; D=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d); PY="$PY -B"; FAILED=0
step() { echo "== $1"; shift; K=0
  while ! "$@" > "$W/out.txt" 2>&1; do      # a busy computer: wait up to ten minutes; any other error counts
    if grep -q "REFUSED" "$W/out.txt" && ! grep -q "RESULT" "$W/out.txt" && [ $K -lt 60 ]; then K=$((K+1)); sleep 10; else tail -5 "$W/out.txt"; echo "STEP FAILED"; FAILED=1; return; fi; done
  tail -${LINES_OUT:-3} "$W/out.txt"; }
step "computer" $PY "$D/guard.py"
[ $FAILED = 1 ] && { echo "RESULT NOT RUN (computer busy)"; exit 2; }
CXX=${CXX:-c++}
step "compile the certifying program" $CXX -O3 -ffp-contract=off -std=c++17 -o "$W/certify" "$D/certify.cpp"
step "compile the ring program" $CXX -O3 -ffp-contract=off -std=c++17 -o "$W/ring_bound" "$D/ring_bound.cpp"
echo "== special functions of the certifying program"; "$W/certify" test < /dev/null > "$W/t.txt"; cat "$W/t.txt"; if grep -q BAD "$W/t.txt" || ! grep -q "contour test" "$W/t.txt"; then echo "STEP FAILED"; FAILED=1; fi
step "letters of the contour edges, rule of the paper" $PY "$D/contour_test.py"
echo "== CONTROL: letters by the column only; this must fail"
if $PY "$D/contour_test.py" column > "$W/out.txt" 2>&1; then echo "the control passed: ERROR"; FAILED=1; elif grep -q "RESULT FAIL" "$W/out.txt"; then tail -3 "$W/out.txt"; echo "(failed, as it must)"; else echo "the control did not run"; FAILED=1; fi
step "table of the static chain" $PY "$D/table_check.py" "$D/inputs/table.txt" "$D/inputs/nodes.txt"
LINES_OUT=70; step "coverage of (0, nu_0] from the stored outputs" $PY "$D/make_tables.py" check; LINES_OUT=3
if [ "$MODE" = quick ]; then
  step "uniform chain, sample" $PY "$D/uniform_chain.py" "$D/inputs/nodes.txt" 4
  step "ring of 12 sites, sample" $PY "$D/ring_check.py" "$W/ring_bound" "$D/inputs/nodes.txt" 12 5
  step "certified runs, sample u = 0" $PY "$D/run_lines.py" "$W/certify" "$D/inputs/u0_a.in" "$W/a.log" q1_0_0.04_0_0 q9_0_0.04_0_0 s_0_0.04_0_0
  step "certified runs, sample u = 4" $PY "$D/run_lines.py" "$W/certify" "$D/inputs/u4.in" "$W/b.log" q1_0.89_0.91_3.95_4.05
  step "trial state, sample" $PY "$D/trial_state.py" "$D/inputs/states.txt" "$D/inputs/u4.in" q1_0.89_0.91_3.95_4.05
  step "second program, sample" $PY "$D/check_float.py" "$D/logs/u0_a.log" "$D/inputs/u0_a.in" q1_0_0.04_0_0
else
  step "uniform chain" $PY "$D/uniform_chain.py" "$D/inputs/nodes.txt"
  step "ring of 12 sites" $PY "$D/ring_check.py" "$W/ring_bound" "$D/inputs/nodes.txt" 12
  [ "$MODE" = full14 ] && step "ring of 14 sites" $PY "$D/ring_check.py" "$W/ring_bound" "$D/inputs/nodes.txt" 14
  for f in "$D"/inputs/*.in; do b=$(basename "$f" .in)
    step "certified runs $b" $PY "$D/run_lines.py" "$W/certify" "$f" "$W/$b.log"
    head -1 "$f" | grep -q FREE || step "trial states $b" $PY "$D/trial_state.py" "$D/inputs/states.txt" "$f"
    grep -q "^RUN" "$f" && step "second program $b" $PY "$D/check_float.py" "$D/logs/$b.log" "$f"
  done
fi
rm -r "$W"
[ $FAILED = 0 ] && echo "RESULT ALL PASSED" || { echo "RESULT FAILED"; exit 1; }
