#!/bin/bash
# bash run.sh main | control | test | ball | onemode   (PY = python 3 with numpy and python-flint; every process below 290 MB)
cd "$(dirname "$0")" || exit 1; PY=${PY:-python3}; O=${OUT:-logs}; mkdir -p "$O"; export OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 OMP_NUM_THREADS=2
case $1 in
main) $PY -B tail.py .25 10 > "$O/tail.log"; $PY -B small.py .25 10 01234 "$O/small.json" > "$O/small.log"; $PY -B big.py .25 10 .1 10000 "$O/big.json" > "$O/big.log"; tail -qn 1 "$O/small.log" "$O/big.log";;
control) for D in .255 .28 .33; do for x in "small.py $D 10 0" "big.py $D 10 .1 10000"; do echo "== $x"; $PY -B $x "$O/c.json" 2>&1 | grep -E "PASS|REFUSED|w-part"; done; done > "$O/control.log"; rm -f "$O/c.json"; cat "$O/control.log";;
test) $PY -W ignore -B check.py .25 10 1 200 > "$O/check.log"; cat "$O/check.log";;
onemode) $PY -B onemode.py > "$O/onemode.log"; cat "$O/onemode.log";;
ball) for i in 0 1 2 3; do $PY -B ball.py .25 10 big $i 4 "$O/big.json"; done > "$O/ball.log"; for c in 0 1 2 3 4; do $PY -B ball.py .25 10 small $c "$O/small.json"; done >> "$O/ball.log"; cat "$O/ball.log";;
esac
