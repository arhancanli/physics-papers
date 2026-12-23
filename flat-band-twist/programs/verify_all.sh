#!/bin/sh
# Runs the programs, tests and controls listed in pieces.txt, writes out/NAME.log and out/NAME.exit, and compares the output with logs/.
# usage: sh verify_all.sh [python] [number of processes at a time, default 1] [NAME ...]
# Every piece is a separate short run.  A piece that has finished is not run again: after an interruption call the script again; delete out/ to
# start from the beginning.  With NAMEs only these pieces are run and judged.  Options for python can be given in the variable PYFLAGS.
# Last line ALL VERIFIED and exit status 0 only if every piece has finished, every program succeeds, every control is refused and every log agrees
# with logs/.  Only the end points of descent.py may differ (other computers can end in another local minimum); they are counted separately.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; JOBS="${2:-1}"; [ $# -gt 2 ] && shift 2 || shift $#; WANT="$*"
export PY PYFLAGS OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
mkdir -p out
todo() { while read -r n rest; do case " ${WANT:-$n} " in *" $n "*) [ -e "out/$n.exit" ] || echo "$n $rest" ;; esac; done < pieces.txt; }
[ -n "$(todo)" ] && todo | xargs -P "$JOBS" -L 1 sh -c 'f=$1; shift; "$PY" $PYFLAGS "./$f.py" "$@" > "out/$0.log" 2>&1; r=$?; [ $r -ge 128 ] || echo $r > "out/$0.exit"'
bad=0; done=0; all=0; differ=0; other=0
while read -r n rest; do
  case " ${WANT:-$n} " in *" $n "*) ;; *) continue ;; esac
  all=$((all+1)); [ -e "out/$n.exit" ] || { echo "$n: not finished"; bad=1; continue; }
  r=$(cat "out/$n.exit"); done=$((done+1))
  case $n in
    control_*) if [ "$r" != 0 ] && grep -q '^REFUSED' "out/$n.log"; then m="control refused"; else m="CONTROL NOT REFUSED"; bad=1; fi ;;
    *) if [ "$r" = 0 ] && grep -q '^RESULT' "out/$n.log"; then m=$(grep '^RESULT' "out/$n.log"); else m="PROGRAM FAILED"; bad=1; fi ;;
  esac
  if "$PY" $PYFLAGS ./compare_logs.py "out/$n.log" "logs/$n.log" 2> /dev/null; then c="agrees with logs/"
  elif case $n in descent_*) "$PY" $PYFLAGS ./compare_logs.py "out/$n.log" "logs/$n.log" 1 2> /dev/null ;; *) false ;; esac; then c="another end point than in logs/"; other=$((other+1))
  else c="DIFFERS from logs/"; differ=$((differ+1)); bad=1; fi
  echo "$n: $m ($c)"
done < pieces.txt
echo "finished: $done of $all pieces; logs that differ from logs/: $differ; searches with another end point: $other"
[ -n "$WANT" ] && { [ "$bad" = 0 ] && echo "the named pieces are verified" || echo "FAILED OR INCOMPLETE"; exit $bad; }
[ "$done" = "$all" ] && { "$PY" $PYFLAGS ./collect.py out || bad=1; }
[ "$bad" = 0 ] && echo "ALL VERIFIED" || echo "FAILED OR INCOMPLETE"
exit $bad
