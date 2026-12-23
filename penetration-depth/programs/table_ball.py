# Table 1 in ball arithmetic. Lower bounds are cut, upper bounds are raised, after the last printed digit.  I_2 < 0.64289, I_3 < 0.45535 from constants_ball.py / constants_walk.py
from flint import arb, ctx
from fractions import Fraction
import math
ctx.prec = 120; I = {2: arb('0.64289'), 3: arb('0.45535')}; pi = arb.pi()
def lam(s): return ((1+4/s).sqrt()-1)/2                      # lam*(s) = q/(1-q), q+1/q-2 = s
def down(x, k): return '%.*f' % (k, math.floor(float(x.lower())*10**k*(1-1e-15))/10**k)
def up(x, k): return '%.*f' % (k, math.ceil(float(x.upper())*10**k*(1+1e-15))/10**k)
ROWS = [(3, '0.01', '0.01'), (3, '0.1', '0.01'), (3, '1', '0.01'), (3, '2', '0.01'), (3, '0.1', '1'), (2, '0.1', '0.01'), (2, '0.5', '0.01')]
for d, u, s in ROWS:
    U, S = arb(u), arb(s); n = 1-2*I[d]*(U/2).sqrt(); assert n > 0
    lo, B, A = lam(S), lam(S*n), lam(S*n*n); v = (1-lo/A).sqrt(); H0 = 1/(1/pi+2*pi/(S*n*n))
    print('ROW', d, u, s, '|', down(n, 3), down(lo, 3), up(B, 3), up(A, 3), down(A*(1-v), 2), up(A*(1+v), 2), down(H0, 5))
for d, m in ((3, '2.41'), (2, '1.20')):
    n = 1-2*I[d]*(arb(m)/2).sqrt(); print('RANGE d', d, 'U/J =', m, 'gives n >', down(n, 6)); assert n > 0
print('RESULT table_ball done')
