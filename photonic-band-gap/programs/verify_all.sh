#!/bin/sh
# usage: sh verify_all.sh [python] [number of processes] [all|quick]          quick: crystal A and the controls
#
# The work is cut into independent pieces of about a minute. The output of the piece T is out/T.log. A verified piece leaves the file
# out/done/T, which contains a checksum of all programs and data, and it is not repeated unless one of these files is changed. After an
# interruption of any kind start the same command again. Everything is verified when the last line is ALL VERIFIED.
# If the variable BEFORE contains a command, it is run before each piece (for example one that waits until enough memory is free).
PY=${1:-python3}; J=${2:-4}; MODE=${3:-all}
N1=25; N2=50     # cubes per piece for program 1 and program 2
cd "$(dirname "$0")" || exit 1; mkdir -p out/done
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1

p1() { $PY -I program1/cert1.py "$@"; }                                              # name, options, w1, w2, ...
p2() { export COEF=coefficients/$1.txt; ./out/cert2 "$@"; }                           # name, w1, w2, cut-offs, range (0/1), cubes (0/1)
cube2() { export LIST=cube CUBE="$1"; shift; p2 "$@"; }                              # the same for one cube
cover() { $PY -I check_cover.py "$@" && $PY -I check_cover.py "$@" control; }
lines() { [ "$(grep -c -E "$1" "$L")" -eq "$2" ]; }                                  # the log has exactly $2 lines of the form $1
pieces() { lines "^PIECE .* s PROVED$" "$1" && lines "NOT PROVED" "$2"; }            # $1 proved, $2 refused

one() { # $1 = name of the piece, for example cubes1_A_0025: program 1, crystal A, 25 cubes beginning with number 25 of the list
  T=$1; L=out/$T.log; [ -n "$KEY" ] || exit 1; [ "$(cat "out/done/$T" 2>/dev/null)" = "$KEY" ] && return
  s=$(echo "$T" | cut -d_ -f2); n=$(echo "$T" | cut -d_ -f3)
  case $s in B) a=0.5045; b=0.6000; R="6.5 8";; C) a=0.6372; b=0.6650; R="5.5 7.5";; *) a=0.4638; b=0.5127; R="5.5 7.5";; esac
  a2=${a#0.}; b2=${b#0.}
  ${BEFORE:-true}
  case $T in
    definition) $PY -I check_definition.py;;
    data1_*)  p1 $s sym,table,range;;                                                # (C1), (C2) and the coefficient file
    data2_*)  p2 $s $a2 $b2 $R 1 0;;
    cover1_*) cover cubes/p1_$s.txt 16384 2048;;                                     # (C5); then without one needed cube
    cover2_*) cover cubes/p2_$s.txt 1024 48;;
    cubes1_*) p1 $s list $a $b cubes/p1_$s.txt "$n" $N1;;                            # (C3), (C4)
    cubes2_*) export LIST=cubes/p2_$s.txt FIRST=$n COUNT=$N2; p2 $s $a2 $b2 $R 0 1;;
    # controls: cubes and points where the statement is false or cannot be proved. low, high: first the interval of the theorem, which has
    # to be proved there, then the false one. big: two cubes that are too large for the test at the vertices (program 2: first their centres)
    ctl1_low)  p1 A list 0.4638 0.5127 cube 14942 9126 0 1;    p1 A list 0.4625 0.5127 cube 14942 9126 0 1;;
    ctl1_high) p1 A list 0.4638 0.5127 cube 8192 8192 8192 1;  p1 A list 0.4638 0.5140 cube 8192 8192 8192 1;;
    ctl1_N)    p1 N sym,table,range,list 0.6000 0.6010 cube 14336 14336 2048 1;;
    ctl1_M)    p1 M sym,table,range,list 0.6980 0.7020 cube 15434 8716 0 1;;
    ctl1_big)  p1 A list 0.4638 0.5127 cube 15104 8960 256 256;  p1 A list 0.4638 0.5127 cube 8448 8448 8448 256;;
    ctl2_low)  cube2 "934 570 0 0" A 4638 5127 5.5 7.5 0 1;    cube2 "934 570 0 0" A 4625 5127 5.5 7.5 0 1;;
    ctl2_high) cube2 "512 512 512 0" A 4638 5127 5.5 7.5 0 1;  cube2 "512 512 512 0" A 4638 5140 5.5 7.5 0 1;;
    ctl2_N)    cube2 "896 896 128 0" N 6000 6010 5.5 6.5 1 1;;
    ctl2_M)    cube2 "965 545 0 0" M 6980 7020 5.5 7.5 1 1;;
    ctl2_big)  for h in 0 24; do cube2 "936 552 24 $h" A 4638 5127 5.5 7.5 0 1; done; for h in 0 12; do cube2 "516 516 516 $h" A 4638 5127 5.5 7.5 0 1; done;;
  esac > "$L" 2>&1
  case $T in
    definition) lines "^DEFINITION AGREES" 1;;
    data1_*)  lines "symmetry True|agrees: True|range 1<=eps<=[0-9.]* True" 3;;
    data2_*)  lines "agrees: True|^range proved" 2;;
    cover*)   lines "^cubes in list .* COVERS$" 1 && lines "^removed .* DOES NOT COVER$" 1;;
    cubes*)   pieces 1 0;;
    ctl?_low|ctl?_high) pieces 1 1;;
    ctl1_[MN]) pieces 0 1 && lines "symmetry True|agrees: True|range 1<=eps<=[0-9.]* True" 3;;
    ctl2_[MN]) pieces 0 1 && lines "agrees: True|^range proved" 2;;
    ctl1_big) pieces 0 2 && lines "^FAIL at a vertex" 2;;
    ctl2_big) pieces 2 2;;
  esac && { echo "$KEY" > "out/done/$T"; echo "OK        $T"; } || echo "NOT DONE  $T  (see $L)"
}
if [ "$MODE" = one ]; then one "$4"; exit 0; fi

KEY=$(cat verify_all.sh check_*.py program1/*.py program2/cert2.cpp coefficients/*.txt cubes/*.txt | $PY -I -c 'import sys,hashlib; print(hashlib.sha256(sys.stdin.buffer.read()).hexdigest())'); export KEY
case $(uname) in Darwin) LAP="-framework Accelerate";; *) LAP=${LAP:-"-llapack -lblas"};; esac
[ -x out/cert2 ] && [ "$(cat out/done/compiled 2>/dev/null)" = "$KEY" ] || { ${CXX:-c++} -O3 -std=c++17 program2/cert2.cpp $LAP -o out/cert2 && echo "$KEY" > out/done/compiled; } || { echo "program 2 does not compile"; exit 1; }
[ "$MODE" = quick ] && X=A || X="A B C"
{ echo definition; for p in 1 2; do for c in low high N M big; do echo ctl${p}_$c; done; done
  for s in $X; do for p in 1 2; do echo data${p}_$s; echo cover${p}_$s; [ $p = 1 ] && d=$N1 || d=$N2
    awk -v p=$p -v s=$s -v d=$d '(NR-1)%d==0{printf "cubes%d_%s_%04d\n",p,s,NR-1}' cubes/p${p}_$s.txt; done; done; } > out/jobs.txt
xargs -P "$J" -I{} sh verify_all.sh "$PY" 1 one {} < out/jobs.txt

n=0; m=0; while read -r T; do m=$((m+1)); [ "$(cat "out/done/$T" 2>/dev/null)" = "$KEY" ] && n=$((n+1)); done < out/jobs.txt
[ $n -eq $m ] || { echo "NOT YET VERIFIED: $n of $m pieces; start the same command again for the others"; exit 1; }
for s in $X; do for p in 1 2; do # the pieces together: is every cube of the list among them?
  cat out/cubes${p}_${s}_*.log | awk -v p=$p -v s=$s -v w=$(($(wc -l < cubes/p${p}_$s.txt))) '/^PIECE/{for(i=1;i<NF;i++){if($i=="cubes")c+=$(i+1);if($i=="(F)")f+=$(i+1);if($i=="(V)")v+=$(i+1);if($i=="cpu")t+=$(i+1);
       if($i=="N"){if(!lo||$(i+1)<lo)lo=$(i+1);if($(i+3)>hi)hi=$(i+3)}}}
    END{printf "crystal %s, program %d: %d of %d cubes, (F) %d, (V) %d, N %d to %d, cpu %.1f minutes\n",s,p,c,w,f,v,lo,hi,t/60; exit (c!=w)}' || { echo "NOT VERIFIED"; exit 1; }; done; done
echo "ALL VERIFIED ($MODE: $n of $m pieces)"
