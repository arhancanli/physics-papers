#!/bin/sh
# sh verify.sh PYTHON logs    : reads the reference logs and compares them with the paper (seconds)
# sh verify.sh PYTHON         : runs again everything except the large blocks: geometry, three norm programs, tests, hexagon, some small types with both block programs (about ten minutes, below 200 MB)
# sh verify.sh PYTHON blocks  : in addition all types for d = 6 to 11 with both block programs (days on one thread, 3.2 GB)
PY="${1:-python3}"; MODE="$2"; HERE=$(cd "$(dirname "$0")" && pwd); TEX="$HERE/../kagome-higher-spin-gap.tex"; bad=0
step(){ echo "== $1"; shift; "$@" || { bad=1; echo "STEP FAILED"; }; }
step "logs" "$PY" -I -B "$HERE/check_logs.py"
step "paper against logs" "$PY" -I -B "$HERE/check_paper.py" "$TEX" "$HERE/logs"
step "control: a changed number must be found" "$PY" -I -B "$HERE/check_paper.py" "$TEX" "$HERE/logs" control
if [ "$MODE" != logs ]; then
  O=$(mktemp -d); echo "working folder $O"; CXX="${CXX:-c++}"
  if [ "$(uname)" = Darwin ]; then LA="-framework Accelerate"; else LA="-llapack -lblas"; fi
  for p in blocks_one blocks_two strands norm_table; do $CXX -O3 -std=c++17 "$HERE/$p.cpp" -o "$O/$p" $LA 2>/dev/null || { echo "cannot compile $p"; exit 1; }; done
  same(){ if cmp -s "$1" "$2"; then echo "same as the reference log"; else echo "differs from the reference log:"; diff "$1" "$2" | head -5; return 1; fi; }
  g1(){ "$PY" -I -B "$HERE/geometry_one.py" > "$O/g1" && same "$O/g1" "$HERE/logs/geometry_one.log"; }; step "geometry, program one" g1
  g2(){ "$PY" -I -B "$HERE/geometry_two.py" > "$O/g2" && same "$O/g2" "$HERE/logs/geometry_two.log"; }; step "geometry, program two" g2
  s1(){ "$O/strands" dump 10 > "$O/a"; "$O/strands" tdump 10 > "$O/b"; "$O/strands" dump 13 > "$O/c"; "$O/strands" tdump 13 > "$O/d"; "$PY" -I -B "$HERE/norm_one.py" "$O/a" "$O/b" "$O/c" "$O/d" > "$O/n1" && same "$O/n1" "$HERE/logs/norm_one.log"; }; step "norm method, program one" s1
  s2(){ "$PY" -I -B "$HERE/norm_two.py" > "$O/n2"; grep -v memory "$O/n2" > "$O/n2a"; grep -v memory "$HERE/logs/norm_two.log" > "$O/n2b"; same "$O/n2a" "$O/n2b"; }; step "norm method, program two" s2
  s3(){ "$O/norm_table" > "$O/t"; "$PY" -I -B "$HERE/norm_three.py" "$O/t" > "$O/n3" && same "$O/n3" "$HERE/logs/norm_three.log"; }; step "norm method, program three" s3
  t1(){ { for d in 2 3; do "$O/strands" test $d; done; for d in 6 7 8 9; do "$O/strands" flux $d; done; } | tee "$O/st"; [ "$(grep -c 'OK$' "$O/st")" = 6 ]; }; step "strand operators against spin vectors, identity of the fluxes" t1
  t2(){ "$PY" -I -B "$HERE/tile_blocks.py" "$O/blocks_one" | tee "$O/ti"; grep -q "runs 578 bad 0 OK" "$O/ti"; }; step "hexagon" t2
  b1(){ r=0; for a in "6 -1 8 10115 9890" "6 -1 4,4 10115 9890" "7 1 7,1 10155 9850" "8 -1 2,2,2,2 10060 9940" "9 1 6 10100 9900" "11 1 1,1,1,1,1,1,1,1 10100 9900"; do set -- $a
      for f in 0 2; do x=$("$O/blocks_one" $1 $2 h3 $3 $f $4 $5 10000 cert | tail -1); echo "$x"; case "$x" in *OK) ;; *) r=1;; esac; done
      for f in 0 1; do x=$("$O/blocks_two" $1 $3 $f $(LC_ALL=C awk "BEGIN{printf \"%.4f %.4f\",$4/10000,$5/10000}") | tail -1); echo "$x"; case "$x" in *OK) ;; *) r=1;; esac; done; done; return $r; }; step "some small types, both block programs" b1
  c1(){ x=$("$O/blocks_one" 6 -1 h3 8 0 10001 9999 10000 cert | tail -1); echo "$x"; case "$x" in *FAIL) return 0;; esac; return 1; }; step "control: a too small interval must fail" c1
  if [ "$MODE" = blocks ]; then for d in 6 7 8 9 10 11; do PYTHON="$PY" step "all types, d = $d" sh "$HERE/run_blocks.sh" "$O/blocks_one" "$O/blocks_two" $d "$O"; grep -c "in .*OK$" "$O/blocks_one_d$d.log" "$O/blocks_two_d$d.log"; grep FAIL "$O/blocks_one_d$d.log" "$O/blocks_two_d$d.log" && bad=1; done; fi
fi
if [ $bad = 0 ]; then echo "ALL VERIFIED"; else echo "NOT VERIFIED"; exit 1; fi
