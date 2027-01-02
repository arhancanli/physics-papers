#!/bin/sh
# Runs the six programs one after the other (Python 3 with numpy and mpmath, below 280 MB, about four minutes). PYTHON=... chooses another interpreter, RUN=... a command that is put in front of every program.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in bounds intervals events classes tables one_face; do
 echo "== $n"; $RUN "$P" -B "$n.py" > "logs/$n.log" 2>&1 || bad=1
 grep -nE "Traceback|Error|nan|WRONG|^I REFUSED|^II REFUSED" "logs/$n.log" && bad=1
 if [ $n = tables ]; then grep "RESULT: all passed" logs/tables.log || bad=1
 elif [ $n = intervals ]; then grep "RESULT: both points certified, all controls refused" logs/intervals.log || bad=1
 elif [ $n = events ]; then echo "points with all events covered: $(grep -c 'not covered 0 ALL COVERED' logs/events.log) of 2; terms taken out and reported: $(grep -c 'reported, as it must be' logs/events.log) of 8"
  [ "$(grep -c 'not covered 0 ALL COVERED' logs/events.log)" = 2 ] && [ "$(grep -c 'reported, as it must be' logs/events.log)" = 8 ] || bad=1
 elif [ $n != one_face ]; then echo "points passed: $(grep -cE '^(I|II) PASSED' "logs/$n.log") of 2; controls refused: $(grep -c 'refused, as it must be' "logs/$n.log") of 6"
  [ "$(grep -cE '^(I|II) PASSED' "logs/$n.log")" = 2 ] && [ "$(grep -c 'refused, as it must be' "logs/$n.log")" = 6 ] || bad=1
 else grep -E '^I' "logs/$n.log" | cut -c1-90; fi
done
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
