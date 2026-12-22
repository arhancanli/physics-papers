# Negative controls: each altered line must be refused by both programs.
# 1. every printed lower bound, raised by one unit in its last digit;  2. ranges that are too large;  3. wrong integer inequalities.
# usage: python3 -I controls.py table.txt
import subprocess, sys, os, tempfile
from decimal import Decimal
here = os.path.dirname(os.path.abspath(__file__)); C = []
for l in open(sys.argv[1]):
    w = l.split('#')[0].split()
    if w and w[0] in ('two', 'three'):
        d = Decimal(w[4]); w[4] = format(d+Decimal(1).scaleb(d.as_tuple().exponent), 'f'); C.append(' '.join(w))
C += ['two 12/25 1/3 proj 0', 'two 1/2 0.5347 proj 0', 'three 1/5 0.05205 proj 0', 'tau< 1/2 0.44', 'tau< 0.467 1/3', 'sig< 1/5 0.0520', 'low> 0.994 0', 'eps 1/5 0.438',
      'ineq one 49/100 1', 'ineq one 1/2 99/100', 'ineq two 1/37 10/3', 'ineq two 1/36 33/10', 'ineq three 1/11 60', 'ineq three 1/10 59', 'ineq four 1/51 24/5', 'ineq four 1/50 23/5']
bad = 0
for p in ('constants_a.py', 'constants_b.py'):
    fd, f = tempfile.mkstemp(suffix='.txt'); os.write(fd, ('\n'.join(C)+'\n').encode()); os.close(fd)
    out = subprocess.run([sys.executable, '-I', os.path.join(here, p), f], capture_output=True, text=True).stdout.splitlines(); os.remove(f)
    acc = [x for x in out if x.startswith('ok')]; ref = [x for x in out if x.startswith('REFUSED')]; bad += len(acc)+(len(ref) != len(C))
    print(p, 'refused', len(ref), 'of', len(C)); [print('  WRONGLY ACCEPTED', x) for x in acc]
print('RESULT controls', 'OK' if not bad else 'FAIL')
sys.exit(bool(bad))
