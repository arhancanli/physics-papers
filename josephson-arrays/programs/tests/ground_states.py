# T = 0, fixed charge: rings of 4, 5, 6 islands, torus 3x3, cube of 8 islands; zero, uniform and random offsets, random C and J.
# Each call is one independent piece with its own random numbers.  Lines "claim": the inequalities of the paper; lines "wrong": wrong variants.
# A piece fails if a claim is violated; collect.py checks over all pieces that every wrong variant is violated somewhere.
# A case is skipped if the states next to the cut-off have a weight above 1e-5 (rings) or 2e-3 (torus, cube).
# usage: ground_states.py ring4|ring5|ring6|cube|torus RATIO,RATIO,... [zero|uniform|random]     or     ground_states.py fixed_charge
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from arrays import *
t, w = Tally(), Tally()
def piece(name, r, mode):
    kind, L1, L2, b, nv, cut = {'ring4': ('ring', 4, 1, ring(4), 4, 120), 'ring5': ('ring', 5, 1, ring(5), 5, 90), 'ring6': ('ring', 6, 1, ring(6), 6, 40), 'torus': ('torus', 3, 3, torus(3, 3), 9, 18), 'cube': ('cube', 0, 0, cube(), 8, 20)}[name]      # cut: sum n_x^2 <= cut
    rng = np.random.default_rng([20261222, nv, int(round(100*r))]); one = np.ones(len(b)); z = rowmax(b, one, nv); iu = np.triu_indices(nv, 1); off = ~np.eye(nv, dtype=bool); rim = 1e-5 if nv < 8 else 2e-3
    J, C, q = one, np.full(nv, r), np.zeros(nv); a0 = Sector(nv, b, one, C, q, 0, cut); v0 = a0.ground()[1]; g0 = a0.G(v0)
    if mode == 'random': J = 1+rng.random(len(b)); C = r*(1-.5*rng.random(nv)); q = rng.random(nv)-.5
    for N in {'zero': (0,), 'uniform': (1, 2), 'random': (0, 1)}[mode]:
        s = Sector(nv, b, J, C, q, N, cut); e, v = s.ground()
        if s.edge(v) > rim: t.skipped += 1; continue
        g = s.G(v); E = [Sector(nv, b, J, C, q, N+k, cut).ground()[0] for k in (1, -1)]; D = sum(E)-2*e; n0 = g.sum()/nv**2
        t.add('Theorem 1.1: G >= G at zero offset', np.max(g0[iu]/g[iu]), 1., 1e-4)
        t.add('Lemma 3.2: convexity of E_N', 0., D, 0); t.add('(7.1): second difference of E_N', D*n0*nv, 2*C.mean()); w.add('(7.1) divided by 2', D*n0*nv, C.mean())
        if kind != 'cube':
            ln = lines(kind, L1, L2); A = np.zeros(len(b))
            for L in ln: A[L] = 1. if mode != 'random' else rng.normal()
            h = .02; Y = (8*(s.ground(h*A, v)[0]-e)/h**2-2*(s.ground(2*h*A, v)[0]-e)/(2*h)**2)/3; B = stiffness_bound(b, J, g, A, ln)
            t.add('(5.2): phase stiffness', B, Y, 1e-4); w.add('(5.2) times 4', 4*B, Y)
        if mode != 'random' and kind != 'cube':
            pos = np.array([[i, 0] for i in range(L1)]) if kind == 'ring' else np.array([[i//3, i % 3] for i in range(9)]); gn = np.mean([g[x, y] for x, y in b]); a0_ = n0*nv
            for k in ([(k, 0) for k in range(1, L1)] if kind == 'ring' else [(k, l) for k in range(3) for l in range(3) if k+l]):
                f = np.exp(2j*np.pi*(pos[:, 0]*k[0]/L1+pos[:, 1]*k[1]/L2)); ap = (f.conj()@g@f).real/nv; ep = sum(2-2*np.cos(2*np.pi*c/L) for c, L in zip(k, (L1, L2)))
                t.add('(5.6): infrared bound from folding', ep*a0_**2*ap**2, gn*nv*r*(a0_+ap)); w.add('(5.6) times 4', 4*ep*a0_**2*ap**2, gn*nv*r*(a0_+ap))
    if mode == 'uniform': return
    qq = .3*q; dl = np.abs(qq).max(); s = Sector(nv, b, J, C, qq, 0, cut); e, v = s.ground(); S, Cm = rowmax(b, J, nv), C.min()      # insulator; offsets at most 0.15 from an integer
    if s.edge(v) > rim: t.skipped += 1; return
    g = s.G(v)
    E = min(Sector(nv, b, J, C, qq, k, cut).ground()[0]-e for k in (1, -1)); K = walk(b, J, C, qq, nv); full = lambda K: (np.linalg.inv(np.eye(nv)-K)-np.eye(nv))[off]
    if Cm*(1-4*dl**2) > S: t.add('(1.10): charge gap', np.sqrt(Cm*(Cm-S))-2*dl*Cm, E)
    if Cm > S/2: w.add('(1.10) with S/2 for S', np.sqrt(Cm*(Cm-S/2))-2*dl*Cm, E)
    if K.sum(1).max() < 1: t.add('(1.9): random-walk bound', np.max(g[off]/full(K)), 1.); w.add('(1.9) with K/4 for K', np.max(g[off]/full(K/4)), 1.)
    if mode == 'zero' and r > z: t.add('(6.5): sum of G over y', g.sum(1).max(), (1-z/r)**-.5); w.add('(6.5) with S/2 for S', g.sum(1).max(), (1-z/r/2)**-.5)
if sys.argv[1] == 'fixed_charge':               # Remark 1.5: one additional charge on a ring of 6
    s = Sector(6, ring(6), np.ones(6), np.full(6, 50.), np.zeros(6), 1, 20); g = s.G(s.ground()[1])[0, 3]; w.add('(1.9) in psi_N with N = 1 (Remark 1.5)', g, .04**3/.96)
    print('Remark 1.5: ring of 6, E_C = 50 E_J, N = 1: G(0,3) = %.4f, right side of (1.9) = %.2e' % (g, .04**3/.96))
else:
    for r in sys.argv[2].split(','):
        for mode in sys.argv[3:] or ('zero', 'uniform', 'random'): piece(sys.argv[1], float(r), mode)
t.show('claim'); w.show('wrong', False); bad = sum(t.v.values()); print('RESULT no violation of a claim' if not bad else 'FAILED'); sys.exit(1 if bad else 0)
