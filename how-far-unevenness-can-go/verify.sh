#!/bin/sh
# Runs every check of the paper. Needs Python 3 with numpy and scipy. PYTHON=... chooses another interpreter.
# The new logs go to programs/rerun; those of the paper are in programs/logs (same numbers, other run times).
cd "$(dirname "$0")/programs" || exit 1
P="${PYTHON:-python3}"; L="${LOGS:-rerun}"; mkdir -p "$L"; bad=0
for f in verify second_check third_check; do "$P" -B "$f.py" > "$L/$f.log" || bad=1; cat "$L/$f.log"; done
exit $bad
