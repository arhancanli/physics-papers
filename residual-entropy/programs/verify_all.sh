#!/bin/sh
# sh verify_all.sh [PYTHON] [OUTPUT_FOLDER]     run in the folder "programs". About a minute, one thread, below 300 MB.
# Only the standard library of Python 3.8 or newer is needed. Ends with ALL VERIFIED, or with FAILED and exit code 1.
PY=${1:-python3}; OUT=${2:-out}
stop() { echo "FAILED: $*"; exit 1; }
[ -f picture.txt ] || stop "start this script in the folder programs"
mkdir -p "$OUT" || stop "output folder"
run() { n=$1; want=$2; shift 2; "$PY" -I -B "$@" > "$OUT/$n.log" 2>&1; code=$?; grep -q "$want" "$OUT/$n.log" || { tail -5 "$OUT/$n.log"; stop "$n: expected '$want'"; }; echo "ok   $n: $(grep "$want" "$OUT/$n.log" | tail -1)"; }
run model_search "RESULT method 1: all facts hold, q = 123" model_search.py "$OUT/picture_found.txt"; [ $code = 0 ] || stop "exit code"
cmp -s picture.txt "$OUT/picture_found.txt" || stop "the search gives another picture"
run model_check "RESULT method 2: all facts hold, q = 123" model_check.py picture.txt; [ $code = 0 ] || stop "exit code"
run model_count "RESULT method 3: all facts hold, q = 123" model_count.py picture.txt; [ $code = 0 ] || stop "exit code"
# controls that MUST fail: a rectangular loop, whose four corners are all different, is seen by nearest-neighbour terms
run control_check "RESULT method 2: FAILED" model_check.py control_picture.txt; [ $code = 1 ] || stop "the control did not fail"
run control_count "RESULT method 3: FAILED" model_count.py control_picture.txt; [ $code = 1 ] || stop "the control did not fail"
run exchange_test "RESULT exchange test: passed" exchange_test.py; [ $code = 0 ] || stop "exit code"
run larger_windows "RESULT maxrss" larger_windows.py 1 2 3; [ $code = 0 ] || stop "exit code"
echo "ALL VERIFIED"
