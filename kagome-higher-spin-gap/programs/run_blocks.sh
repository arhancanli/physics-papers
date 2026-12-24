#!/bin/sh
# run_blocks.sh BIN1 BIN2 D [OUT] : all types of the block certificate for one d with both programs, one after the other. Memory up to 3.2 GB, several hours for each d. Without BIN2: "-"
B1="$1"; B2="$2"; D="$3"; O="${4:-.}"; HERE=$(cd "$(dirname "$0")" && pwd); LC_ALL=C; export LC_ALL
case $D in 6) HI=10115; LO=9890;; 7) HI=10155; LO=9850;; 8) HI=10060; LO=9940;; 9|10|11) HI=10100; LO=9900;; *) echo "d = 6 to 11"; exit 2;; esac
if [ $((D%2)) = 0 ]; then SY=-1; else SY=1; fi
: > "$O/blocks_one_d$D.log"; [ "$B2" = - ] || : > "$O/blocks_two_d$D.log"
for l in $("${PYTHON:-python3}" -I -B "$HERE/type_list.py" $D); do
  for f in 0 2; do "$B1" $D $SY h3 $l $f $HI $LO 10000 eig | tail -1; "$B1" $D $SY h3 $l $f $HI $LO 10000 cert | tail -3; done >> "$O/blocks_one_d$D.log"
  [ "$B2" = - ] || for f in 0 1; do "$B2" $D $l $f $(awk "BEGIN{printf \"%.4f %.4f\",$HI/10000,$LO/10000}") | tail -3; done >> "$O/blocks_two_d$D.log"
done
echo "blocks d = $D finished"
