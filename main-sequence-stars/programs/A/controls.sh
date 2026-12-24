#!/bin/sh
# controls that must NOT be certified: wrong start after the search (-bad), a cell too wide, a convective core below the onset, a radiative centre far above it
Q=$1; U1="39.258603690897679 16.358532881578675 0.092738084362656042 -0.85849279637426068"; U2="39.62974468398543 16.596130931959316 0.1562606220479988 0.5976391364229592"; n=0; bad=0
t(){ n=$((n+1)); r=$($Q 0.70 0.02 "$@" -rad .4 | tail -1); echo "control $n: $r  ($*)"; case "$r" in *True*) bad=$((bad+1));; esac; }
t 1 0.005 $U1 -kind 0 -bad 1e-3
t 1 0.06 $U1 -kind 0
t 1.31 0.0001 $U2 -kind 1
t 1.36 0.001 $U2 -kind 0
g=$($Q 0.70 0.02 1 0.005 $U1 -kind 0 -rad .4 | tail -1); echo "good run: $g"; case "$g" in *True*) ;; *) bad=99;; esac
[ $bad = 0 ] && echo "RESULT controls OK" || echo "RESULT controls BAD $bad"
