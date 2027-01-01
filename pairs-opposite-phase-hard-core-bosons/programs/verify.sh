#!/bin/sh
# usage: PYTHON=python3 sh verify.sh     needs numpy and scipy; a few minutes, below 300 MB
cd "$(dirname "$0")" || exit 1
P=${PYTHON:-python3}; bad=0
$P -I -B two_bosons.py || bad=1
$P -I -B field_test.py 600 || bad=1
$P -I -B times_and_temperature.py 1500 || bad=1
$P -I -B pairs_on_tori.py || bad=1
if [ $bad = 0 ]; then echo "VERIFY: all four programs passed, controls violated as they must"; else echo "VERIFY: FAILED"; fi
exit $bad
