#!/bin/bash
# verify.sh            short mode: all exact checks, the certificates of W_0, W_1, W_2 by both chains, the chain for S on 14 legs, controls that must fail (about 15 minutes, one thread, at most 320 MB)
# verify.sh fetch DATA loads the large files into the folder DATA and compares their checksums (fetch_large.sh)
# verify.sh full DATA  also T_0, T_1, T_2, S from the large files in the folder DATA (see certificates/LIST.txt): T_0, T_1 minutes to an hour, T_2 hours and 3 GB, S days of processor time and up to 26 GB
# ONLY=REGEX   runs only the checks whose names match (for a farm: the parts of the full mode as separate jobs); a file needed from an earlier check must be in OUT. The last line then counts only these checks.  NOCXX=1   compiles nothing (for parts without the weights)
# Needs: a C++ compiler, Python 3 with numpy and scipy (requirements.txt). PY = Python to use. Logs: folder OUT (default ./verify-out).
H=$(cd "$(dirname "$0")" && pwd); MODE=${1:-short}; DATA=${2:-}; [ "$MODE" = fetch ] && exec bash "$H/fetch_large.sh" "$DATA" "${3:-}"; [ -n "$DATA" ] && [ -d "$DATA" ] && DATA=$(cd "$DATA" && pwd); PY=${PY:-python3}; OUT=${OUT:-$PWD/verify-out}; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd); bad=0; n=0
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-1} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-1} F30="$H/first" PYTHONDONTWRITEBYTECODE=1
sha(){ if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi | cut -d' ' -f1; }
# must NAME PATTERN COMMAND.. : the output must contain a line with PATTERN;  mustnot = a control: the output must contain PATTERN (the refusal) and nothing that says PROVED or CERTIFIED without NOT
run(){ local name="$1"; shift; "$@" > "$OUT/$name.txt" 2>&1; }
skip(){ [ -n "${ONLY:-}" ] && ! echo "$1" | grep -Eq "$ONLY"; }
must(){ local name="$1" pat="$2"; shift 2; skip "$name" && return; n=$((n+1)); run "$name" "$@"; if grep -Eq "$pat" "$OUT/$name.txt"; then echo "PASS  $name: $(grep -E "$pat" "$OUT/$name.txt" | tail -1 | cut -c1-150)"; else echo "FAIL  $name (see $OUT/$name.txt)"; bad=$((bad+1)); fi; }
control(){ local name="$1" pat="$2"; shift 2; skip "$name" && return; n=$((n+1)); run "$name" "$@"; if grep -Eq "$pat" "$OUT/$name.txt" && ! grep -E "^RESULT" "$OUT/$name.txt" | grep -Ev "NOT|refused|violated [1-9]" | grep -Eq "PROVED|CERTIFIED|violated 0"; then echo "PASS  $name: refused, as it must be"; else echo "FAIL  $name: a false statement was not refused"; bad=$((bad+1)); fi; }
echo "== 1. checksums of the stored certificates"
while read -r s f x; do case "$s" in ''|\#*) continue;; esac
  if [ -e "$H/certificates/$f" ]; then p="$H/certificates/$f"; elif [ -n "$DATA" ] && [ -e "$DATA/$f" ]; then p="$DATA/$f"; else echo "not here: $f $x"; continue; fi
  n=$((n+1)); if [ "$(sha "$p")" = "$s" ]; then echo "PASS  sha256 $f"; else echo "FAIL  sha256 $f"; bad=$((bad+1)); fi
done < "$H/certificates/SHA256.txt"
echo "== 2. geometry and small exact forms"
cd "$H/geometry"
must hexagon_rank "RESULT hexagon PASS" $PY -B hexagon_rank.py
must hexagon_exact "V_T injective True" $PY -B hexagon_exact.py
must dead_nodes "zone step 2 dead nodes 19 \| blocked coarse edges between live nodes: \[\]" $PY -B geo.py
must shield "^RESULT shield.h equal" bash -c "$PY -B shield.py > '$OUT/shield.h'; cmp '$OUT/shield.h' '$H/weights/shield.h' && echo RESULT shield.h equal"
must ears "RESULT ears: windows 384 without ear decomposition 0" $PY -B ears.py 5
must closing "RESULT blocks" $PY -B blocks.py
must replacements "RESULT shiftcheck all identities" $PY -B shiftcheck.py
must starts "^RESULT start, last claim .* touched 0 " $PY -B start.py 5; must starts_ctl "^CONTROL start, claim dropped: .* touched [1-9]" $PY -B start.py 4
must walks "^RESULT raise, case way out .* less than 4 .* violations 0 " $PY -B walks.py 8000
must target_line "RESULT target: .* PASS" $PY -B target.py 4000
must windows_second "patch: hexagons 22 triangles 62 legs 20" $PY -B g5.py
must dead_nodes_own "^step 2 dead nodes .text. 19 live edges that share a triangle or step with the lost patch: \[\]" $PY -B g5b.py
must dead_nodes_second "RESULT zones5.h equal" env ZOUT="$OUT/zones5.h" ZREF="$H/weights/zones5.h" $PY -B g5c.py
must allowed_edges "RESULT allowed edges: lists [0-9]+ controls [0-9]+ PASS" $PY -B allowed_check.py
must figures "RESULT figures written" $PY -B "$H/figures.py"
echo "== 3. weights, integers only"
cd "$H/weights"; for x in w5 w5T s8 lr3 wA3s wA3Tr; do [ -n "${NOCXX:-}" ] && break; c++ -O3 -std=c++17 -o "$OUT/$x" $x.cpp || { echo "FAIL  compile $x"; bad=$((bad+1)); }; done
Z="violated 0,"; A="violated 0 without plan 0"
must    lineA_w5  "$Z" "$OUT/w5" weights_S434.txt .0140 .0220 .0300 .0434
must    lineA_A3  "$A" env SNG=1 TREE=1 WEI=weights_S434.txt "$OUT/wA3s" 1 .0140 .0220 .0300 .0434 .0434 .0434
control lineA_ctl "violated [1-9]" env FIRST=1 "$OUT/w5" weights_S434.txt .0140 .0220 .0300 .0436
must    lineB_w5T "$Z" "$OUT/w5T" weights_L438.txt .0140 .0220 .0300 .0438
control lineB_ctl "violated [1-9]" env FIRST=1 "$OUT/w5T" weights_L438.txt .0140 .0220 .0300 .0442
must    lineC_w5T "$Z" "$OUT/w5T" weights_L440.txt .0111 .0220 .0295 .0440
control lineC_ctl "violated [1-9]" env FIRST=1 "$OUT/w5T" weights_L440.txt .0111 .0220 .0295 .0444
must    list_A    "RESULT list .* all >= 0" $PY -B "$H/weights/check_list.py" weights_S434.txt
must    longrays_A_w5  "RESULT .*[|] COMPLETE: rays of every length"  env LONGRAY=11,9,7,4 "$OUT/w5"  weights_S434.txt .0140 .0220 .0300 .0434
must    longrays_B_w5T "RESULT .*[|] COMPLETE: rays of every length"  env LONGRAY=11,9,7,4 "$OUT/w5T" weights_L438.txt .0140 .0220 .0300 .0438
must    longrays_C_w5T "RESULT .*[|] COMPLETE: rays of every length"  env LONGRAY=11,9,7,4 "$OUT/w5T" weights_L440.txt .0111 .0220 .0295 .0440
must    longrays_A_s8  "RESULT .*[|] COMPLETE: rays of every length"  "$OUT/s8" weights_S434.txt .0140 .0220 .0300 .0434 0 long 11 9 7 4 9 10
must    longrays_B_s8  "RESULT .*[|] COMPLETE: rays of every length"  "$OUT/s8" weights_L438.txt .0140 .0220 .0300 .0438 1 long 11 9 7 4 9 10
must    longrays_C_s8  "RESULT .*[|] COMPLETE: rays of every length"  "$OUT/s8" weights_L440.txt .0111 .0220 .0295 .0440 1 long 11 9 7 4 9 10
must    longrays_A_lr3 "RESULT .*[|] COMPLETE: rays of every length" "$OUT/lr3" tree weights_S434.txt .0140 .0220 .0300 .0434 0
control longrays_ctl   "NOT decided [1-9].*NOT COMPLETE" env LONGRAY=11,9,7,0 "$OUT/w5" weights_S434.txt .0140 .0220 .0300 .0434
control longrays_skip  "not covered [1-9]" env SKIP=20 "$OUT/lr3" tree weights_S434.txt .0140 .0220 .0300 .0434 0
control longrays_gap1  "REFUSED, NOT COMPLETE: rays of 11 to 12 edges" env LONGRAY=13,9,7,4 "$OUT/w5"  weights_S434.txt .0140 .0220 .0300 .0434
control longrays_gap2  "REFUSED, NOT COMPLETE: rays of 10 to 10 edges" env LONGRAY=11,9,7,4 "$OUT/w5T" weights_L438.txt .0140 .0220 .0300 .0438 8 10 8
control longrays_gap3  "REFUSED, NOT COMPLETE: last rays of 9 to 9 edges" env LONGRAY=11,10,7,4 "$OUT/w5" weights_S434.txt .0140 .0220 .0300 .0434
control longrays_gap4  "REFUSED, NOT COMPLETE: rays of 11 to 12 edges" "$OUT/s8" weights_S434.txt .0140 .0220 .0300 .0434 0 long 13 9 7 4 9 10
control longrays_strip "REFUSED, NOT COMPLETE: the strip" env LONGRAY=11,9,7,5 "$OUT/w5" weights_S434.txt .0140 .0220 .0300 .0434
must    families       "RESULT families: lengths up to 14 and up to 25 give the same minimum: True, all >= 0: True" $PY -B families.py weights_S434.txt weights_L438.txt weights_L440.txt
must    rays           "^RESULT rays: cost <= eta m . 6 eta for every ray in all 3 lines: True, 3 eta is enough: True, control 2 eta: False; .* in front of C: True" $PY -B rays.py weights_S434.txt weights_L438.txt weights_L440.txt
must    channel        "RESULT channel gap >= 3 all margins >= 0" $PY -B channel.py 3 weights_S434.txt weights_L438.txt weights_L440.txt
must    list_BC_E      "RESULT list .* all >= 0" $PY -B "$H/weights/check_list.py" weights_L438.txt weights_L440.txt
must    list_BC   "RESULT list .* all >= 0" $PY -B "$H/weights/check_list.py" T weights_L438.txt weights_L440.txt
if [ "$MODE" = full ]; then
 LA="weights_S434.txt .0140 .0220 .0300 .0434 0"; LB="weights_L438.txt .0140 .0220 .0300 .0438 1"; LC="weights_L440.txt .0111 .0220 .0295 .0440 1"
 for z in "B weights_L438.txt .0140 .0220 .0300 .0438 1" "C weights_L440.txt .0111 .0220 .0295 .0440 1"; do must longrays_${z%% *}_lr3 "RESULT .*[|] COMPLETE: rays of every length" "$OUT/lr3" tree ${z#* }; done
 must lists_A_s8 "VIOLATED plans 0 \(\)" "$OUT/s8" $LA 9 10 7; must lists_B_s8 "VIOLATED plans 0 \(\)" "$OUT/s8" $LB 9 10 7; must lists_C_s8 "VIOLATED plans 0 \(\)" "$OUT/s8" $LC 9 10 7
 # longer lists: a test that does not use the lemma on long rays, about 10 minutes each
 [ -n "${NOCXX:-}" ] || c++ -O3 -std=c++17 -DBIG -o "$OUT/s8big" s8.cpp; must biglists_A_s8 "VIOLATED plans 0 \(\)" env DEP=90 "$OUT/s8big" $LA 16 17 12; must biglists_B_s8 "VIOLATED plans 0 \(\)" env DEP=90 "$OUT/s8big" $LB 16 17 12; must biglists_C_s8 "VIOLATED plans 0 \(\)" env DEP=90 "$OUT/s8big" $LC 16 17 12
 for i in $(seq 0 15); do must lineA_B3_$i "^RESULT B3 part $i/16: .* violated 0, without plan 0, " env SNG=1 PART=$i/16 $PY -B wB3s.py weights_S434.txt .0140 .0220 .0300 .0434 .0434 .0434; done
 must lineB_A3 "$A" env SNG=1 TREE=1 WEI=weights_L438.txt "$OUT/wA3Tr" 1 .0140 .0220 .0300 .0438 .0438 .0438
 must lineC_A3 "$A" env SNG=1 TREE=1 WEI=weights_L440.txt "$OUT/wA3Tr" 1 .0111 .0220 .0295 .0440 .0440 .0440
fi
echo "== 4. certificates, first chain"
cd "$H"; T1="PROVED \(rounding bounds\)"; C1=certificates/first
for w in W0 W1 W2; do must first_two_$w "^RESULT two .* window $w rows 54 r 67/64 scale 1.0 $T1" env WINDOW=$w $PY -B first/two30.py $C1/$w.npz; must first_one_$w "^RESULT verify1 .* window $w rows 54 r 67/64 scale 1.0 $T1" env WINDOW=$w $PY -B first/verify30.py $C1/$w.npz; control first_ctl_$w "^RESULT two .* NOT proved" env WINDOW=$w $PY -B first/two30.py $C1/$w.npz .97; done
must first_fields "RESULT control fields: 18 false statements, 0 accepted, 18 of them" $PY -B first/ctl_fields.py $C1/W0.npz $C1/W1.npz
echo "== 5. certificates, second chain"
for x in W0:2 W1:2 W2:3; do w=${x%:*}; for s in p m; do must second_${w}_$s "^RESULT CERTRUN $w:3 .* CERTIFIED" $PY -B second/certrun.py $w:3 ${x#*:} 1 certificates/second/${w}_$s.npz; done; done
control second_ctl_W0 "NOT certified" $PY -B second/ctl_t.py W0:3 2 1 certificates/second/W0_p.npz .0270
echo "== 5a. the chain for S on its small version with 14 legs (this is not S: it tests the programs)"
for s in p m; do must S14_sym_$s "^RESULT symfile" $PY -B first/symfile.py $C1/S14_$s.npz "$OUT/S14_$s.full.npz"; must S14_two_$s "^RESULT twosym rows 3 .* PART PROVED" $PY -B first/two30s.py "$OUT/S14_$s.full.npz"; must S14_half30_$s "^RESULT ctl_half30 .* PASS" $PY -B first/ctl_half30.py "$OUT/S14_$s.full.npz"; must S14_second_$s "^RESULT CERTCONV S0:14 .* CERTIFIED" $PY -B second/certconv.py S0:14 4 1 $C1/S14_$s.npz; done
must S14_join "^RESULT joinS rows 3 legs 14 .* CERTIFIED" $PY -B first/joinS.py 3 "$OUT/S14_two_p.txt" "$OUT/S14_two_m.txt"
must S14_incomplete "^RESULT joinS rows 3 NOT complete" $PY -B first/joinS.py 3 "$OUT/S14_two_p.txt"
if [ "$MODE" = full ]; then
 [ -d "$DATA" ] || { echo "full mode needs the folder with the large files (verify.sh fetch DATA)"; exit 2; }
 export RSSMAX=${RSSMAX:-30000}      # memory limit in MB of the programs in second/ (they stop themselves above it; default 300: too small for T_1, T_2, S)
 echo "== 6. large windows"
 for w in T0 T1; do must first_two_$w "^RESULT two .* window $w rows 54 r 67/64 scale 1.0 $T1" env WINDOW=$w MB=4000 $PY -B first/two30.py "$DATA/$w.npz"; must first_one_$w "^RESULT verify1 .* window $w rows 54 r 67/64 scale 1.0 $T1" env WINDOW=$w MB=8000 $PY -B first/verify30.py "$DATA/$w.npz"; done
 for w in T0 T1; do control first_ctl_$w "^RESULT two .* NOT proved" env WINDOW=$w MB=4000 $PY -B first/two30.py "$DATA/$w.npz" .97; done
 control second_ctl_T0 "NOT certified" $PY -B second/certT.py T0 4 2 4 "$DATA/T0.npz" m .0305; control second_ctl_T1 "NOT certified" $PY -B second/certT.py T1 4 3 4 "$DATA/T1.npz" m .0344
 for s in p m; do must second_T0_$s "^RESULT CERTT .* CERTIFIED both halves" $PY -B second/certT.py T0 4 2 4 "$DATA/T0.npz" $s; must second_T1_$s "^RESULT CERTT .* CERTIFIED both halves" $PY -B second/certT.py T1 4 3 4 "$DATA/T1.npz" $s; done
 # line C needs f(T_0) <= .0111: the window as one matrix, two programs, about 17 GB each; ONEMATRIX=0 leaves them out
 if [ "${ONEMATRIX:-1}" = 1 ]; then must direct_T0_one "^RESULT direct2 54:L0 .*\] PROVED .rounding bounds. f <= 0.0110" env MB=20000 $PY -B direct/direct2.py 54:L0 .019281 .030691; must direct_T0_two "^RESULT direct 54.*T0 .*[|] PROVED .rounding bounds. f <= 0.0110" env MB=20000 NMAX=11 $PY -B direct/direct.py "54|54:T0"; fi
 must T2_expand "RESULT expand" env MB=20000 $PY -B first/expand.py "$DATA/T2.npz" "$OUT/T2full.npz"
 for h in U L; do for s in p m; do must first_two_T2_$h$s "^RESULT two .* window T2 rows 54 r 67/64 scale 1.0 $T1" env WINDOW=T2 MB=7000 HALF=$h SIGN=$s $PY -B first/two30.py "$OUT/T2full.npz"; done; done
 for s in p m; do must second_T2_$s "^RESULT CERTT .* CERTIFIED both halves" $PY -B second/certT.py T2 5 3 4 "$OUT/T2full.npz" $s; done
 control first_ctl_T2 "^RESULT two .* NOT proved" env WINDOW=T2 MB=7000 HALF=U SIGN=p $PY -B first/two30.py "$OUT/T2full.npz" .97; control second_ctl_T2 "NOT certified" $PY -B second/certT.py T2 5 3 4 "$OUT/T2full.npz" p -.0148
 if [ -e "$DATA/S_p.npz" ] && [ -e "$DATA/S_m.npz" ]; then
  for s in p m; do must S_sym_$s "^RESULT symfile" env MB=27000 $PY -B first/symfile.py "$DATA/S_$s.npz" "$OUT/S_$s.full.npz"
   for k in 0 1 2 3 4 5 6 7 8 9 10; do must first_S_${s}_$k "^RESULT twosym .* PART PROVED" env MB=28500 SECT=$k $PY -B first/two30s.py "$OUT/S_$s.full.npz"; done
   must second_S_$s "^RESULT CERTCONV S0:3 .* CERTIFIED" $PY -B second/certconv.py S0:3 5 4 "$DATA/S_$s.npz"; done
  must first_S_join "^RESULT joinS rows 54 .* CERTIFIED" $PY -B first/joinS.py 54 "$OUT"/first_S_*.txt
 elif ! skip first_S_join; then echo "OPEN  no certificate files for S: nothing is claimed about S"; bad=$((bad+1)); fi
fi
echo "== 7. numbers of the paper against the logs"
must paper_numbers "RESULT paper numbers agree" $PY -B "$H/check_paper.py" "$OUT"
echo; echo "RESULT verify.sh $MODE: $n checks, $bad failed"; [ $bad = 0 ]
