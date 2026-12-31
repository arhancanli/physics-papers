#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER        some minutes, one thread, below 280 MB. Needs numpy, scipy and a C++ compiler (c++). The last line must be RESULT ALL PASSED.
# FULL=1 bash verify.sh PYTHON OUTFOLDER        repeats both certificates of condition (C) completely and the slowest part of onetc (about half an hour more); their logs are in the folder logs.
# This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; mkdir -p "${2:?outfolder}" || exit 1; O=$(cd "$2" && pwd); export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
cc() { c++ -std=c++17 -O2 -ffp-contract=off -o "$O/$1" "$2" || bad "compiler: $1"; }
# 1. Python programs: tests in floating point (limit, checks), Theorem 4 (separation, separation2). Damaged statements must be refused, and none of these controls may be missing.
py() { "$PY" -B "$H/$1.py" > "$O/$1.log" 2>&1 || bad "$1"; tail -1 "$O/$1.log" | grep -q "^RESULT ok" || bad "$1"; [ "$(grep -c '^CONTROL.*: refused$' "$O/$1.log")" = "$2" ] || bad "controls of $1"
  if grep -qE "ACCEPTED|FAIL|Traceback|nan" "$O/$1.log"; then bad "$1: a control was accepted or a test failed"; fi; echo "passed: $1, with $2 controls refused"; }
py limit 2; py checks 5; for x in separation separation2; do py $x 3; [ "$(grep -c ': CERTIFIED$' "$O/$x.log")" = 2 ] || bad "Theorem 4, $x"; done
# 2. one transition temperature for each doping, falling with the doping
cc onetc "$H/onetc.cpp"; sl=("0.3 0.174 0.24" "0.3 0.24 0.30" "0.3 0.30 0.32" "0.4 0.25 0.29" "0.4 0.29 0.333"); [ -n "$FULL" ] && sl+=("0.3 0.32 0.346"); for a in "${sl[@]}"; do "$O/onetc" $a || bad "onetc $a"; done | tee "$O/onetc.log"
[ "$(grep -c 'FALLING: CERTIFIED' "$O/onetc.log")" = "${#sl[@]}" ] || bad "one transition temperature"; "$O/onetc" 0.3 0.24 0.26 damage > "$O/onetc_control.log" && bad "control of onetc accepted"; grep -q "not certified" "$O/onetc_control.log" || bad "control of onetc"; echo "passed: onetc, with 1 control refused"
# 3. condition (C), program with interval arithmetic: the stored trees are checked completely in exact arithmetic; some parts are computed again and must pass in place of the stored ones
cc boxes "$H/second/boxes.cpp"; rm -rf "$O/trees"; mkdir -p "$O/trees"; tar xzf "$H/logs/trees.tar.gz" -C "$O/trees" || bad "trees"; T="$O/trees"; parts="8 13"; [ -n "$FULL" ] && parts=$(seq 0 31)
chk() { "$PY" -I "$H/second/check.py" $1 "$T"/$2_*.txt > "$O/$3" 2>&1; grep -q "^RESULT OK" "$O/$3"; }
for x in "a 0.3 0.174 0.346" "b 0.4 0.25 0.333"; do set -- $x; chk "$2 $3 $4" $1 "tree_$1.log" || bad "stored tree $1"; "$O/boxes" face $2 $3 $4 1.6 0 1 > "$T/$1_face.txt"
  for p in $parts; do "$O/boxes" tree $2 $3 $4 1.6 $p 32 60000 > "$T/$1_$p.txt" || bad "part $p of tree $1"; done; chk "$2 $3 $4" $1 "tree_$1.log" || bad "tree $1 with new parts"; cat "$O/tree_$1.log"; done
f="$T/b_13.txt"; cp "$f" "$O/keep"; n=$(grep -n '^L 6' "$f" | head -1 | cut -d: -f1); sed "${n}d" "$O/keep" > "$f"; chk "0.4 0.25 0.333" b c1.log && bad "control: a missing box was accepted"; awk -v n=$n 'NR==n{$7="-1e-9"}{print}' "$O/keep" > "$f"; chk "0.4 0.25 0.333" b c2.log && bad "control: a wrong verdict was accepted"
cp "$O/keep" "$f"; chk "0.4 0.24 0.333" b c3.log && bad "control: a wider interval was accepted"; "$O/boxes" tree 0.4 0.24 0.242 1.6 12 32 1500 > "$O/c4.log" && bad "control: doping .24 at J/t = .4 was certified"; echo "passed: boxes, with 4 controls refused"
# 4. condition (C), other program (double precision, other quadrature), slices of the smaller intervals
cc cert "$H/cert.cpp"; sl=("0.3 0.19 0.20" "0.3 0.20 0.22" "0.3 0.22 0.24" "0.3 0.24 0.26" "0.3 0.26 0.28" "0.3 0.28 0.30"); [ -n "$FULL" ] && sl+=("0.3 0.30 0.32" "0.4 0.28 0.30" "0.4 0.30 0.32")
for a in "${sl[@]}"; do "$O/cert" $a 4e10 || bad "cert $a"; done | cut -c1-200 | tee "$O/cert.log"; [ "$(grep -c CERTIFIED "$O/cert.log")" = "${#sl[@]}" ] || bad "cert"
for a in "0.3 0.165 0.17" "0.4 0.23 0.24"; do "$O/cert" $a 1e9 >> "$O/cert_control.log" && bad "control of cert accepted: $a"; done; echo "passed: cert, with 2 controls refused"
rm -rf "$O/trees" "$O/keep"; echo "RESULT ALL PASSED"
