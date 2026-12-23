# Table 1 of the paper: lower bounds for H_0(L), the finite-size formula at the end of Section 6, in ball arithmetic (python-flint). The point (q, t0) is found in floating point; the bound at that point is then evaluated with balls.
import sys
from collections import Counter
from fractions import Fraction
from math import pi, sqrt
import numpy as np
from scipy.special import erf
from flint import arb, ctx
ctx.prec = 120
ROWS = ((3, '0.1', '0.0001'), (3, '1', '0.0001'), (3, '4', '0.0001'), (3, '1', '1'), (2, '1', '0.0001'), (2, '1', '1'))
I_UP = {2: arb('0.64289'), 3: arb('0.45535')}                     # upper bounds, constants_ball.py and constants_walk.py
def modes(L, d):
    one = Counter(min(k, L-k) for k in range(L)); cur = Counter({(): 1})
    for _ in range(d):
        new = Counter()
        for t, m in cur.items():
            for k, c in one.items(): new[tuple(sorted(t+(k,)))] += m*c
        cur = new
    return cur
def down(x, n=5): return int(float(x.lower())*10**n)/10**n       # cut, not rounded (all numbers are positive)
def limit(d, u, g):
    n = 1-I_UP[d]*(arb(u)/2).sqrt(); return 1/(1/arb.pi()+2*arb.pi()/(arb(g)*n*n))
for d, u, g in ROWS:
    r, g2, out = float(u)/2, float(g), []
    for L in (4, 8, 16, 64):
        md = modes(L, d); keys = list(md); mult = np.array([md[k] for k in keys], float); V = L**d
        e = np.array([sum(2-2*np.cos(2*pi*k/L) for k in t) for t in keys]); nz = e > 1e-14; best = (-9,)
        for t0 in np.geomspace(.02, 60, 160)*L*L:
            al = (mult[nz]*erf(np.sqrt(t0*e[nz]))/np.sqrt(e[nz])).sum()/V+2*sqrt(t0/pi)/V; be = (mult*np.exp(-t0*e)).sum()/sqrt(pi*t0); nu = sqrt(r)*al
            if nu >= 1: continue
            q = np.linspace(nu, .9999, 200); a = (1-q)*((1+q)/2-nu); h = 1/(1/(2*a+1e-300)+g2/(2*pi*pi))-sqrt(r)*(1-q)*be/L**(d-2); i = int(h.argmax())
            if h[i] > best[0]: best = (h[i], q[i], t0)
        if best[0] <= 0: out.append('none'); continue
        fr = lambda x, n: (lambda f: arb(f.numerator)/arb(f.denominator))(Fraction(round(x*n), n)); q, t0 = fr(best[1], 10**6), fr(best[2], 10**3)
        P = arb.pi(); s1 = [2-2*(2*P*k/L).cos() for k in range(L//2+1)]; al = arb(0); be = arb(0)
        for t in keys:
            if sum(t) == 0: al += 2*(t0/P).sqrt(); be += 1; continue
            l = sum((s1[k] for k in t), arb(0)); al += md[t]*(t0*l).sqrt().erf()/l.sqrt(); be += md[t]*(-t0*l).exp()
        al /= V; be /= (P*t0).sqrt(); sr = (arb(u)/2).sqrt(); a = (1-q)*((1+q)/2-sr*al)
        if not a > 0: sys.exit('FAILED: a > 0 not certified')
        out.append(down((1/(1/(2*a)+arb(g)/(2*P*P))-sr*(1-q)*be/arb(L)**(d-2))/(2*P)))     # H_0(L)/(g^2 J)
    print('ROW d', d, 'U/J', u, 'g2J', g, 'H_0(L)/(g^2 J) at L=4,8,16,64 >=', out, 'limit >=', down(limit(d, u, g)/arb(g)), flush=True)
print('LARGE d 3 U/J 1: H_0 at g^2 J = 1, 100, 10000 >=', [down(limit(3, '1', g), 4) for g in ('1', '100', '10000')])
print('RESULT table done')
