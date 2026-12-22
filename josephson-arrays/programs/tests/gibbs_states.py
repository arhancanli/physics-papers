# T > 0, all charges: rings of 3 and 4 islands.  Each call is one independent piece.  Lines "claim" and "wrong" as in ground_states.py.
# usage: gibbs_states.py 3|4 TEMPERATURE     or     gibbs_states.py charges01
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from arrays import *
t, w = Tally(), Tally()
def piece(nv, T):
    b = ring(nv); s = Thermal(nv, b, {3: 100, 4: 30}[nv]); one = np.ones(nv); iu = np.triu_indices(nv, 1); off = ~np.eye(nv, dtype=bool); rng = np.random.default_rng([5, nv, int(round(100*T))]); full = lambda K: np.linalg.inv(np.eye(nv)-K)-np.eye(nv)
    for r in (.3, 1, 2.5, 6):
        s.solve(one, r*one, 0*one, T)
        if s.tail() > 3e-3: t.skipped += 1; continue
        g0 = s.G()
        if nv == 4:
            for k in (1, 2):
                f = np.exp(2j*np.pi*k*np.arange(4)/4); a = (f.conj()@g0@f).real/4; e = 2-2*np.cos(np.pi*k/2); B = np.sqrt(r/e)/np.tanh(np.sqrt(r*e)/(2*T))
                t.add('(4.4): infrared bound at zero offset', a, B); w.add('(4.4) divided by 3', a, B/3)
        for _ in range(2):
            J = 1+rng.random(nv); C = r*(1-.5*rng.random(nv)); q = rng.random(nv)-.5; F = s.solve(J, C, q, T)
            if s.tail() > 3e-3: t.skipped += 1; continue
            g = s.G(); t.add('Theorem 1.1: G >= G at zero offset', np.max(g0[iu]/g[iu]), 1., 1e-3)
            A = np.ones(nv); h = .03; F1, F2 = (s.solve(J, C, q, T, k*h*A) for k in (1, 2)); Y = (8*(F1-F)-(F2-F)/2)/(3*h*h); B = stiffness_bound(b, J, g, A, [list(range(nv))])
            t.add('(5.2): phase stiffness', B, Y); w.add('(5.2) times 4', 4*B, Y)
            qq = .6*q; s.solve(J, C, qq, T); g = s.G(); K = walk(b, J, C, qq, nv)
            if K.sum(1).max() < 1:
                c = 1+1/np.expm1(C*(1-2*qq)/T)+1/np.expm1(C*(1+2*qq)/T)
                t.add('(1.9): random-walk bound', np.max(g[off]/(full(K)*c)[off]), 1.); w.add('(1.9) with K/4 for K', np.max(g[off]/full(K/4)[off]), 1.)
def two_level(q, C=1., J=1., T=.5):              # two islands with the charges 0 and 1 only
    e = np.array([2*C*q*q, 2*C*(1-q)**2, C*(q*q+(1-q)**2)-J/2, C*(q*q+(1-q)**2)+J/2]); p = np.exp(-(e-e.min())/T); return (p[2]-p[3])/2/p.sum()
if sys.argv[1] == 'charges01':
    for q in (2., 3., 4.): w.add('Theorem 1.1 with the charges 0 and 1 only', two_level(0.), two_level(q))
else: piece(int(sys.argv[1]), float(sys.argv[2]))
t.show('claim'); w.show('wrong', False); bad = sum(t.v.values()); print('RESULT no violation of a claim' if not bad else 'FAILED'); sys.exit(1 if bad else 0)
