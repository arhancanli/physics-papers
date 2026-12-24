#!/bin/sh
# usage: verify_all.sh PYTHON [logs]     runs all programs and compares with Table 1 of the paper; last line ALL VERIFIED
# with "logs": no run, only the reference logs are compared
cd "$(dirname "$0")" || exit 1
PY=${1:-python3}; export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
if [ "$2" = logs ]; then D=logs; else
  D=${OUT:-out}; mkdir -p "$D"
  for j in "criterion curve" "criterion trial" "examples" "second"; do
    set -- $j; n=$(echo "$j" | tr ' ' '-')
    $PY -B "$1.py" $2 > "$D/$n.log" 2> "$D/$n.err" || { echo "FAILED $j"; tail -3 "$D/$n.err"; exit 1; }
    echo "ran $j"
  done
fi
for n in criterion-curve criterion-trial examples second; do grep -q "^RESULT .*OK$" "$D/$n.log" || { echo "FAILED $n"; exit 1; }; done
$PY -B compare.py "$D" || exit 1
echo "ALL VERIFIED"
