#!/bin/sh
# Runs program 2, one case after another (single thread, a few MB of memory, about 1 minute per "max" case).
# usage: run_prog2.sh OUTDIR part [part ...]   parts: bare control density1 density15 density2 radius radiuscores hand cores1 cores2
cd "$(dirname "$0")" || exit 1
OUT=$1; shift; mkdir -p "$OUT"
[ -x "$OUT/prog2" ] || ${CXX:-c++} -O2 -std=c++17 -ffp-contract=off -o "$OUT/prog2" prog2.cpp || exit 1
for part in "$@"; do
  case $part in
    bare)      set -- "max bare 1 SLy";;
    control)   set -- "max bare 3 SLy";;
    density1)  set -- "max 1 1 SLy";;
    density15) set -- "max 1.5 1 SLy";;
    density2)  set -- "max 2 1 SLy";;
    radius)    set -- "radius 1 1 SLy 1.4" "radius 1 1 SLy 2.0" "radius 1.5 1 SLy 1.4" "radius 1.5 1 SLy 2.0" "radius 2 1 SLy 1.4" "radius 2 1 SLy 2.0";;
    hand)      set -- "cmin 1 1 SLy" "cmin 1.5 1 SLy" "cmin 2 1 SLy 0.05" "cmin 2 1 SLy"; for c in FPS WFF1 AP4 MPA1 MS1 ENG; do set -- "$@" "cmin 1 1 $c" "cmin 2 1 $c 0.05"; done;;
    radiuscores) set --; for c in FPS WFF1 AP4 MPA1 MS1 ENG; do set -- "$@" "radius 2 1 $c 2.0"; done;;
    cores1)    set --; for c in FPS WFF1 AP4 MPA1 MS1 ENG; do set -- "$@" "max 1 1 $c"; done;;
    cores2)    set --; for c in FPS WFF1 AP4 MPA1 MS1 ENG; do set -- "$@" "max 2 1 $c"; done;;
    *) echo "unknown part $part"; exit 2;;
  esac
  : > "$OUT/prog2_$part.log"
  for a in "$@"; do nice -n 10 "$OUT/prog2" $a >> "$OUT/prog2_$part.log" 2>&1; done
  grep RESULT "$OUT/prog2_$part.log"
done
