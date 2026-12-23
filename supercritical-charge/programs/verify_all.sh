#!/bin/sh
# usage: sh verify_all.sh [python]     Every part writes logs/<part>.log and is skipped if that log already has a line RESULT.
# So the run can be stopped at any time and started again. One process, one thread, below 0.4 GB. Delete logs/ to start afresh.
cd "$(dirname "$0")" || exit 1; PY=${1:-python3}; mkdir -p logs/p1 logs/p2
part() { log=logs/$1.log; shift; n=0
  while [ $n -lt 3 ]; do n=$((n+1)); if grep -q '^RESULT' "$log" 2>/dev/null; then return; fi; echo "running $log"; nice -n 10 "$PY" "$@" > "$log" 2>&1; [ $? -lt 128 ] && return; echo "  stopped from outside: repeated"; done; }
part p1_zcr p1_zcr.py
part p2_zcr p2_zcr.py
part p1_stirling_test p1_stirling_test.py
part p2_pole p2_pole.py 1000
part lit_compare lit_compare.py
part p1/1sA_01 p1_res.py 1sA edge 170 logs/p1/1sA_01.boxes
part p1/1sA_02 p1_res.py 1sA 170 172 logs/p1/1sA_02.boxes
part p1/1sA_03 p1_res.py 1sA 172 174 logs/p1/1sA_03.boxes
part p1/1sA_04 p1_res.py 1sA 174 176 logs/p1/1sA_04.boxes
part p1/1sA_05 p1_res.py 1sA 176 177.5 logs/p1/1sA_05.boxes
part p1/1sA_06 p1_res.py 1sA 177.5 178.5 logs/p1/1sA_06.boxes
part p1/1sA_07 p1_res.py 1sA 178.5 179.5 logs/p1/1sA_07.boxes
part p1/1sA_08 p1_res.py 1sA 179.5 180.25 logs/p1/1sA_08.boxes
part p1/1sA_09 p1_res.py 1sA 180.25 181 logs/p1/1sA_09.boxes
part p1/2pA_01 p1_res.py 2pA edge 184 logs/p1/2pA_01.boxes
part p1/2pA_02 p1_res.py 2pA 184 186 logs/p1/2pA_02.boxes
part p1/2pA_03 p1_res.py 2pA 186 187 logs/p1/2pA_03.boxes
part p1/2pA_04 p1_res.py 2pA 187 188 logs/p1/2pA_04.boxes
part p1/2pA_05 p1_res.py 2pA 188 189 logs/p1/2pA_05.boxes
part p1/1sF_01 p1_res.py 1sF edge 171 logs/p1/1sF_01.boxes
part p1/1sF_02 p1_res.py 1sF 171 174 logs/p1/1sF_02.boxes
part p1/1sF_03 p1_res.py 1sF 174 176.5 logs/p1/1sF_03.boxes
part p1/1sF_04 p1_res.py 1sF 176.5 178 logs/p1/1sF_04.boxes
part p1/1sF_05 p1_res.py 1sF 178 179 logs/p1/1sF_05.boxes
part p1/1sF_06 p1_res.py 1sF 179 180 logs/p1/1sF_06.boxes
part p1/1sF_07 p1_res.py 1sF 180 181 logs/p1/1sF_07.boxes
part p1/2pF_01 p1_res.py 2pF edge 183.5 logs/p1/2pF_01.boxes
part p1/2pF_02 p1_res.py 2pF 183.5 185.5 logs/p1/2pF_02.boxes
part p1/2pF_03 p1_res.py 2pF 185.5 187 logs/p1/2pF_03.boxes
part p1/2pF_04 p1_res.py 2pF 187 188 logs/p1/2pF_04.boxes
part p1/2pF_05 p1_res.py 2pF 188 189 logs/p1/2pF_05.boxes
part p2/1sA_01 p2_all.py 1sA 169.74 169.76 logs/p2/1sA_01.boxes
part p2/1sA_02 p2_all.py 1sA 169.76 169.79 logs/p2/1sA_02.boxes
part p2/1sA_03 p2_all.py 1sA 169.79 169.84 logs/p2/1sA_03.boxes
part p2/1sA_04 p2_all.py 1sA 169.84 169.95 logs/p2/1sA_04.boxes
part p2/1sA_05 p2_all.py 1sA 169.95 170.2 logs/p2/1sA_05.boxes
part p2/1sA_06 p2_all.py 1sA 170.2 170.7 logs/p2/1sA_06.boxes
part p2/1sA_07 p2_all.py 1sA 170.7 171.5 logs/p2/1sA_07.boxes
part p2/1sA_08 p2_all.py 1sA 171.5 172.5 logs/p2/1sA_08.boxes
part p2/1sA_09 p2_all.py 1sA 172.5 173.5 logs/p2/1sA_09.boxes
part p2/1sA_10 p2_all.py 1sA 173.5 174.5 logs/p2/1sA_10.boxes
part p2/1sA_11 p2_all.py 1sA 174.5 175.5 logs/p2/1sA_11.boxes
part p2/1sA_12 p2_all.py 1sA 175.5 176.5 logs/p2/1sA_12.boxes
part p2/1sA_13 p2_all.py 1sA 176.5 177.25 logs/p2/1sA_13.boxes
part p2/1sA_14 p2_all.py 1sA 177.25 178 logs/p2/1sA_14.boxes
part p2/1sA_15 p2_all.py 1sA 178 179 logs/p2/1sA_15.boxes
part p2/1sA_16 p2_all.py 1sA 179 180 logs/p2/1sA_16.boxes
part p2/1sA_17 p2_all.py 1sA 180 181 logs/p2/1sA_17.boxes
part p2/2pA_01 p2_all.py 2pA 182.66 182.68 logs/p2/2pA_01.boxes
part p2/2pA_02 p2_all.py 2pA 182.68 182.71 logs/p2/2pA_02.boxes
part p2/2pA_03 p2_all.py 2pA 182.71 182.76 logs/p2/2pA_03.boxes
part p2/2pA_04 p2_all.py 2pA 182.76 182.87 logs/p2/2pA_04.boxes
part p2/2pA_05 p2_all.py 2pA 182.87 183.12 logs/p2/2pA_05.boxes
part p2/2pA_06 p2_all.py 2pA 183.12 183.6 logs/p2/2pA_06.boxes
part p2/2pA_07 p2_all.py 2pA 183.6 184.5 logs/p2/2pA_07.boxes
part p2/2pA_08 p2_all.py 2pA 184.5 185.5 logs/p2/2pA_08.boxes
part p2/2pA_09 p2_all.py 2pA 185.5 186.5 logs/p2/2pA_09.boxes
part p2/2pA_10 p2_all.py 2pA 186.5 187.25 logs/p2/2pA_10.boxes
part p2/2pA_11 p2_all.py 2pA 187.25 188 logs/p2/2pA_11.boxes
part p2/2pA_12 p2_all.py 2pA 188 189 logs/p2/2pA_12.boxes
part p2/1sF_01 p2_all.py 1sF 169.72 169.74 logs/p2/1sF_01.boxes
part p2/1sF_02 p2_all.py 1sF 169.74 169.77 logs/p2/1sF_02.boxes
part p2/1sF_03 p2_all.py 1sF 169.77 169.82 logs/p2/1sF_03.boxes
part p2/1sF_04 p2_all.py 1sF 169.82 169.93 logs/p2/1sF_04.boxes
part p2/1sF_05 p2_all.py 1sF 169.93 170.18 logs/p2/1sF_05.boxes
part p2/1sF_06 p2_all.py 1sF 170.18 170.7 logs/p2/1sF_06.boxes
part p2/1sF_07 p2_all.py 1sF 170.7 171.5 logs/p2/1sF_07.boxes
part p2/1sF_08 p2_all.py 1sF 171.5 172.5 logs/p2/1sF_08.boxes
part p2/1sF_09 p2_all.py 1sF 172.5 173.5 logs/p2/1sF_09.boxes
part p2/1sF_10 p2_all.py 1sF 173.5 174.5 logs/p2/1sF_10.boxes
part p2/1sF_11 p2_all.py 1sF 174.5 175.5 logs/p2/1sF_11.boxes
part p2/1sF_12 p2_all.py 1sF 175.5 176.5 logs/p2/1sF_12.boxes
part p2/1sF_13 p2_all.py 1sF 176.5 177.25 logs/p2/1sF_13.boxes
part p2/1sF_14 p2_all.py 1sF 177.25 178 logs/p2/1sF_14.boxes
part p2/1sF_15 p2_all.py 1sF 178 179 logs/p2/1sF_15.boxes
part p2/1sF_16 p2_all.py 1sF 179 180 logs/p2/1sF_16.boxes
part p2/1sF_17 p2_all.py 1sF 180 181 logs/p2/1sF_17.boxes
part p2/2pF_01 p2_all.py 2pF 182.19 182.21 logs/p2/2pF_01.boxes
part p2/2pF_02 p2_all.py 2pF 182.21 182.24 logs/p2/2pF_02.boxes
part p2/2pF_03 p2_all.py 2pF 182.24 182.29 logs/p2/2pF_03.boxes
part p2/2pF_04 p2_all.py 2pF 182.29 182.4 logs/p2/2pF_04.boxes
part p2/2pF_05 p2_all.py 2pF 182.4 182.65 logs/p2/2pF_05.boxes
part p2/2pF_06 p2_all.py 2pF 182.65 183.1 logs/p2/2pF_06.boxes
part p2/2pF_07 p2_all.py 2pF 183.1 184 logs/p2/2pF_07.boxes
part p2/2pF_08 p2_all.py 2pF 184 185 logs/p2/2pF_08.boxes
part p2/2pF_09 p2_all.py 2pF 185 186 logs/p2/2pF_09.boxes
part p2/2pF_10 p2_all.py 2pF 186 187 logs/p2/2pF_10.boxes
part p2/2pF_11 p2_all.py 2pF 187 188 logs/p2/2pF_11.boxes
part p2/2pF_12 p2_all.py 2pF 188 189 logs/p2/2pF_12.boxes
rm -f logs/glue.log logs/controls.log
part glue glue.py
part controls controls.py
part planted_errors planted_errors.py
bad=0; ok() { if grep -q -- "$2" "logs/$1.log"; then echo "passed  $1"; else echo "FAILED  $1"; bad=1; fi; }
[ "$(grep -c 'sign_ok=True nodeless=True' logs/p1_zcr.log)" = 22 ] && echo "passed  p1_zcr" || { echo "FAILED  p1_zcr"; bad=1; }
[ "$(grep -c 'confirmed=True.*shifted_refused=True' logs/p2_zcr.log)" = 22 ] && echo "passed  p2_zcr" || { echo "FAILED  p2_zcr"; bad=1; }
[ "$(grep -c 'unique_zero=True' logs/p2_pole.log)" = 10 ] && echo "passed  p2_pole" || { echo "FAILED  p2_pole"; bad=1; }
[ "$(cat logs/p1/*.log logs/p2/*.log | grep -c '^RESULT')" = 84 ] && echo "passed  all 84 pieces of the resonance ranges" || { echo "FAILED  pieces"; bad=1; }
ok p1_stirling_test '^RESULT failures 0; wrong old bound caught in 3 of 3'; ok glue '^RESULT failures 0'; ok controls '^RESULT failures 0 of 62 checks'; ok planted_errors '^RESULT failures 0 of 14 planted errors'; ok lit_compare '^RESULT done'
[ $bad = 0 ] && echo "VERIFY RESULT: all parts passed and all controls were refused" || echo "VERIFY RESULT: something failed"
