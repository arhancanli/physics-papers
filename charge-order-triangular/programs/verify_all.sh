#!/bin/sh
# usage: sh verify_all.sh PYTHON [part ...]      all parts, or only the named ones
# Every part is a short independent run; its output must be identical to logs/PART.log and its exit status must be the expected one.
# A control must also print the reason that is expected for its wrong input, so a program that does not run is never counted as a refusal.
# A part that is killed from outside (status 137) is repeated; a part that was paused or interrupted can be run again alone, by its name.  WRITE=1 writes new reference logs instead of comparing.
cd "$(dirname "$0")" || exit 1
PY=${1:-python3}; [ $# -gt 0 ] && shift; WANT=" $* "
CC=${CC:-cc}; T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; BAD=0; DONE=0; NEED=
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
part() { # name, expected status, command
  name=$1; want=$2; shift 2
  case "$WANT" in "  ") ;; *" $name "*) ;; *) return ;; esac
  try=0
  while :; do
    "$@" > "$T/$name.log" 2> "$T/$name.err"; st=$?; try=$((try+1))
    [ $st -eq 137 ] && [ $try -lt 5 ] || break
    echo "$name: killed from outside, repeated"; sleep 20
  done
  DONE=$((DONE+1))
  if [ -n "$NEED" ] && ! grep -qF -- "$NEED" "$T/$name.log"; then
    echo "FAILED   $name (status $st, the expected reason is missing: $NEED)"; head -5 "$T/$name.err"; BAD=1; return
  fi
  if [ "$WRITE" = 1 ]; then cp "$T/$name.log" "logs/$name.log"; fi
  if [ $st -eq "$want" ] && cmp -s "$T/$name.log" "logs/$name.log"; then echo "ok       $name"
  else echo "FAILED   $name (status $st, expected $want)"; head -5 "$T/$name.err"; diff "$T/$name.log" "logs/$name.log" | head -5; BAD=1; fi
}
control() { NEED=$1; shift; name=$1; shift; part "$name" 1 "$@"; NEED=; } # expected reason, name, command
c() { src=$1; shift; "$CC" -O2 -o "$T/$src" "$src.c" -lm && "$T/$src" "$@"; }
# nearest-neighbour model
part kappa_1 0 c kappa_1
part kappa_2 0 "$PY" kappa_2.py
part numbers_nn_1 0 "$PY" numbers_nn_1.py
part numbers_nn_2 0 "$PY" numbers_nn_2.py
part slide_nn_1 0 "$PY" slide_nn_1.py 1 1500
part slide_nn_2 0 "$PY" slide_nn_2.py 1 400
part exact_1 0 "$PY" exact_1.py
part exact_2 0 "$PY" exact_2.py 3 2
# two gates
for d in 1 1.5 2 3 4 5; do
  part kernel_1_d$d 0 "$PY" check_kernel_1.py kernels/kernel_d$d.txt
  part kernel_2_d$d 0 c check_kernel_2 kernels/kernel_d$d.txt
done
part lemmas_1 0 "$PY" lemmas_1.py
part lemmas_2 0 c lemmas_2
part numbers_lr_1 0 "$PY" numbers_lr_1.py
part numbers_lr_2 0 c numbers_lr_2
part slide_lr 0 "$PY" slide_lr.py 1 500
part merging 0 "$PY" merging.py 1 60
# controls: wrong input, must be refused for the reason in quotes
control "REFUSED ('F', " control_noshift "$PY" slide_nn_1.py 1 300 control
control "FAIL F(n)-F(n2)=" control_wrongshift "$PY" slide_nn_2.py 3 60 wrongshift
control "FAIL amplitude/sign" control_fluxplain "$PY" slide_nn_2.py 4 60 fluxplain
control "R=6.5e+00 cbar/V=-6.990367" control_altered_1 "$PY" check_kernel_1.py kernels/control_d1_altered.txt
control "R=6.5e+00 cbar/V=-6.990367" control_altered_2 c check_kernel_2 kernels/control_d1_altered.txt
control "4194304 cells, 219429 not certified" control_raised_1 "$PY" check_kernel_1.py kernels/kernel_d1.txt 1.02
control "4000000 cells, 209302 not certified" control_raised_2 c check_kernel_2 kernels/kernel_d1.txt 1.02
control "'fails': 6.0" control_lr_shift "$PY" slide_lr.py 5 30 control
[ $BAD -eq 0 ] && echo "ALL VERIFIED ($DONE parts)" || { echo "SOMETHING FAILED"; exit 1; }
