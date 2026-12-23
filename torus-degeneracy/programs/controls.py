# Negative controls: each altered line must be refused by both programs.
# 1. every printed lower bound, raised by one unit in its last digit;  2. every printed upper bound, lowered in the same way;
# 3. wrong hypotheses: sides that are too short, flux out of range, a planar gap of 1/3, a condition on mu that fails.
# usage: python3 -I controls.py table.txt
import subprocess, sys, os, tempfile
from decimal import Decimal
here = os.path.dirname(os.path.abspath(__file__)); C = []
for l in open(sys.argv[1]):
    w = l.split('#')[0].split()
    if w and w[0] != 'side>':
        d = Decimal(w[-1]); e = Decimal(1).scaleb(d.as_tuple().exponent); w[-1] = format(d-e if w[0][-1] == '<' else d+e, 'f')
        if w[0] != 'low>': C.append(' '.join(w))
C += ['side> 1/6 12 9', 'side> 1/5 11 9', 'side> 1/4 10 9', 'side> 1/3 8 9', 'side> 2/5 8 9', 'side> 9/20 7 9', 'side> 0.47 7 9', 'dev< 0.496 9 1', 'torus 0.496 9 0.4716 proj 0', 'torus 0.497 1000 0.4716 proj 0',
      'devall< 0.496 8 25.78 1', 'devall< 0.47 7 25.78 0.44', 'tauall< 0.48 25.78 0.344', 'side> 1/4 22 20', 'side> 1/3 19 20', 'side> 2/5 17 20', 'side> 9/20 16 20', 'low> 0.994 0', 'torus 12/25 1000 1/3 proj 0', 'torus 1/2 1000 0.5347 proj 0', 'torus 1/3 20 0.0752 proj 0',
      'lens 1000000 1/3 1/1000000 0', 'lens 1000000 0.5347 1/5 0', 'lens 100 0.5347 1/100 0', 'plane 1/3 20 0.5347 97/10000 proj 0', 'plane 1/4 100 0.3334 9/10000 proj 0', 'nonsense 1 2']
bad = 0
for p in ('constants_a.py', 'constants_b.py'):
    fd, f = tempfile.mkstemp(suffix='.txt'); os.write(fd, ('\n'.join(C)+'\n').encode()); os.close(fd)
    out = subprocess.run([sys.executable, '-I', os.path.join(here, p), f], capture_output=True, text=True).stdout.splitlines(); os.remove(f)
    acc = [x for x in out if x.startswith('ok')]; ref = [x for x in out if x.startswith('REFUSED')]; bad += len(acc)+(len(ref) != len(C))
    print(p, 'refused', len(ref), 'of', len(C)); [print('  WRONGLY ACCEPTED', x) for x in acc]
print('RESULT controls', 'OK' if not bad else 'FAIL')
sys.exit(bool(bad))
