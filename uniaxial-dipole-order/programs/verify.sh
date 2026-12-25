#!/bin/sh
# usage: sh programs/verify.sh PYTHON [logs]     from the folder that contains the paper; with "logs" only the stored output is compared
PY=${1:-python3}; H=$(cd "$(dirname "$0")" && pwd); T="$H/../uniaxial-dipole-order.tex"
if [ "$2" = "logs" ]; then "$PY" -I -B "$H/check_paper.py" "$H/logs" "$T"; exit $?; fi
W=$(mktemp -d) || exit 1; echo "output in $W"
for p in small_tests cert_a cert_b; do echo "running $p"; "$PY" -I -B "$H/$p.py" > "$W/$p.log" 2>&1; tail -n 1 "$W/$p.log"; done
"$PY" -I -B "$H/check_paper.py" "$W" "$T"
