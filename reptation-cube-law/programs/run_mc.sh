#!/bin/sh
# usage: sh run_mc.sh [test]     compiles chain_mc.c and simulates.
# "test": one short run (a few seconds). Without it: all runs of Table 1, one after the other (about an hour, one thread, 2 MB).
cd "$(dirname "$0")" || exit 1
${CC:-cc} -O3 -o chain_mc chain_mc.c -lm || exit 1
if [ "$1" = test ]; then ./chain_mc 12 4 20000 1; echo "RESULT chain_mc done"; exit 0; fi
while read -r a; do ./chain_mc $a || exit 1; done <<L
25 2 8000 101
25 4 6000 102
25 6 5000 103
50 2 4000 111
50 4 2500 112
50 6 1800 113
50 2 4000 114
50 4 2500 115
50 6 1800 116
100 2 380 121
100 4 190 122
100 6 130 123
100 2 380 124
100 4 190 125
100 6 130 126
100 2 380 127
100 4 190 128
100 6 130 129
100 2 380 130
100 4 190 131
100 6 130 132
200 2 28 141
200 4 14 142
200 2 28 143
200 4 14 144
200 2 28 145
200 4 14 146
200 2 28 147
200 4 14 148
L
echo "RESULT chain_mc done"
