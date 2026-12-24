"""Test of Lemma 6 in chain 2 (function invr of chain2_defects.py) on a function whose reciprocal length is far below double precision at the edge of the box.
There eta can only come from the start value. The control leaves out the lines that remove the noise near the edge, once with two and once with six Newton steps.
usage: python test_inverse.py chain2_defects.py [K,U,P]"""
import sys, math, time, resource
import numpy as np
from flint import fmpz_poly, fmpz
B = 120
ONE = 1 << B
s = open(sys.argv[1]).read()
M = tuple(int(x) for x in sys.argv[2].split(',')) if len(sys.argv) > 2 else (90, 2, 2)
code = s[s.index('def say('):s.index("f_ = open(fn, 'rb')")] + s[s.index('def invr('):s.index('def pairs(')]
a, b = code.index('    # a start value only'), code.index('    v = F(np.array([toint(')
two = 'for _ in range(2):'
assert code.count(two) == 1
noisy = code[:a] + code[b:]
res = {}
for name, c in (('program', code), ('control, noise left, 2 Newton steps', noisy), ('control, noise left, 6 Newton steps', noisy.replace(two, 'for _ in range(6):'))):
    g = dict(np=np, math=math, time=time, resource=resource, sys=sys, fmpz_poly=fmpz_poly, fmpz=fmpz, B=B, ONE=ONE, t0=time.time())
    exec(c, g)
    x = np.zeros([2 * q + 1 for q in M], object)
    for (k, u, p), v in {(1, 0, 0): 1.0, (0, 0, 0): -0.45, (1, 1, 0): 1e-10, (0, -1, 0): 2e-10, (1, 0, 1): 1e-10, (2, 1, -1): 1e-11}.items():
        x[k + M[0], u + M[1], p + M[2]] = g['toint'](v)
    v3, v2, eta, vn, q = g['invr'](g['F'](x))
    res[name] = eta / ONE
    print('%-38s eta %.2e, radius of 1/|x|^3 %.2e' % (name, eta / ONE, v3.r / ONE))
m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
e = list(res.values())
print('box %d,%d,%d, %.0f MB' % (*M, m))
print('RESULT inverse', 'OK' if e[0] < 1e-24 and e[1] > 1e-19 and e[2] > 1e-23 else 'BAD')
