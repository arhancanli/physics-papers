"""Breaks the assumptions a little and counts how often each statement fails.  Usage: check_break.py [SAMPLES]"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bilayer import *
from math import comb
NS = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1].isdigit() else 6
bad = 0
def test(name, ok):
    global bad
    bad += not ok; print(('ok    ' if ok else 'FAILED')+' '+name, flush=True)
def onemats(n, N):
    st = np.array(sorted(sum(1 << i for i in s) for s in combinations(range(n), N)), dtype=np.int64); out = []
    for a in range(n):
        for b in range(n):
            U = np.zeros((n, n)); U[a, b] = 1; out.append(one_body(st, U, 0).toarray())
    return np.array(out)
class Obs:
    """two-body averages between the layers from the state vector, N1, N2 electrons, n modes per layer"""
    def __init__(s, n, N1, N2): s.n = n; s.E1 = onemats(n, N1); s.E2 = onemats(n, N2); s.sh = (comb(n, N2), comb(n, N1)); s.N1 = N1
    def __call__(s, v):
        X = v.reshape(s.sh); m = len(s.E1)
        Y = np.array([X @ e.T for e in s.E1]).reshape(m, -1); Z = np.array([e.T @ X for e in s.E2]).reshape(m, -1)
        return Y @ Z.conj().T, Y @ X.conj().ravel(), (Z @ X.conj().ravel()).conj()          # <E1_ab E2_cd>, <E1_ab>, <E2_cd>
def s12(G, n1, n2, M): r, l = M.ravel(), M.conj().T.ravel(); return (r @ G @ l - (r @ n1)*(l @ n2)).real
def excitons(G, W, N1, n):                                               # <O+O>, O = sum W_mk c+_m2 c_k1
    return N1 - np.einsum('ma,nb,abnm->', W.conj(), W, G.reshape(n, n, n, n)).real
def disorder(D, rng):
    U = np.zeros((D, D), complex)
    for s in range(D):
        for t in range(D):
            if (s, t) != (0, 0): U += rng.normal()*np.exp(-np.pi/2/D*(min(s, D-s)**2+min(t, D-t)**2))*np.exp(2j*np.pi*rng.random())*weyl(D, s, t)
    U = U+U.conj().T; return U/np.sqrt(np.trace(U@U).real/D)
D = 6; Q = quads(D, D, conserve=False); L = np.sqrt(2*np.pi*D); cl = [(s, t) for s in range(D) for t in range(D) if s or t]; WW = [weyl(D, s, t) for s, t in cl]
secs = {k: basis(D, *k) for k in [(3, 3), (3, 4), (2, 3), (2, 4)]}; pats = {k: pattern(s, Q) for k, s in secs.items()}; obs = Obs(D, 3, 3); f = s111(secs[3, 3], D)
def run(d, U1, U2, V11, V22=None, sign=1.0):
    a0 = amp(Q, D, V11, V2_torus(D, coul(d, sign)), V22); e = {}
    for k, st in secs.items():
        H = ham(st, pats[k], a0)
        if U1 is not None: H = H+one_body(st, U1, 0)+one_body(st, U2, D)
        w, v = low(H, 1); e[k] = w[0]
        if k == (3, 3): psi = v[:, 0]; H1 = H
    tw = []
    for ax, ay in [(.5, 0), (0, .5), (.25, .25)]:
        ph = lambda qx, qy: coul(d, sign)(qx, qy)*np.exp(1j*(qx*ax+qy*ay)*L/D)
        H = ham(secs[3, 3], pats[3, 3], amp(Q, D, V11.astype(complex), V2_torus(D, ph), V22))
        if U1 is not None: H = H+one_body(secs[3, 3], U1, 0)+one_body(secs[3, 3], U2, D)
        tw.append(low(H, 1)[0][0]-e[3, 3])
    G, n1, n2 = obs(psi); S = [s12(G, n1, n2, W) for W in WW]; x = [excitons(G, W, 3, D) for W in WW]; x0 = excitons(G, np.eye(D), 3, D)
    return dict(ov=abs(f@psi), S=max(S), Smin=min(S), x=x0-max(x), x0=x0, tw=min(tw), twm=max(tw), mu=e[3, 4]+e[2, 3]-e[3, 3]-e[2, 4])
V11 = V2_torus(D, coul(0)); thick = lambda w: V2_torus(D, lambda x, y: coul(0)(x, y)*np.exp(-w*np.hypot(x, y)))
bound = comb(6, 3)**-.5; ds = [.5, 1, 1.5, 2, 3]
print('D=6 torus, 3+3 electrons. Failures out of the runs at d = .5, 1, 1.5, 2, 3; in brackets the worst value divided by the size of the quantity in the clean system')
print('overlap with 111 | pair weight between layers > 0 | excitons not densest at Q=0 | twist lowers energy | mixed chemical potential < 0')
clean = {d: run(d, None, None, V11) for d in ds}
for d in ds: c = clean[d]; print(f"  clean d {d}: overlap {c['ov']:.3f}  largest S12 {c['S']:.1e} smallest {c['Smin']:.3f}  excitons at Q=0 {c['x0']:.3f} lead {c['x']:.3f}  twist {c['tw']:.1e}  mixed term {c['mu']:.4f}")
def table(name, make, n):
    rng = np.random.default_rng(7); out = []; tot = np.zeros(5, int); worst = np.zeros(5)
    for d in ds:
        c = clean[d]
        for i in range(n):
            r = run(d, *make(rng)); z = np.array([(r['ov']-bound)/c['ov'], -r['S']/abs(c['Smin']), r['x']/c['x0'], r['tw']/max(c['twm'], 1e-9), r['mu']/c['mu']])
            b = z < -1e-7; tot += b; worst = np.minimum(worst, z); out.append(b)
    o = np.array(out).reshape(len(ds), n, 5).sum(1); guard()
    print(f'{name}: '+' | '.join(f'{tot[j]} of {n*len(ds)} {o[:, j].tolist()} ({worst[j]:+.2f})' for j in range(5)), flush=True); return tot
def dis(W, mode):
    def g(rng):
        u = W*disorder(D, rng)
        return (u, -u, V11) if mode == 'opposite' else (u, u, V11) if mode == 'same' else (u, W*disorder(D, rng), V11)
    return g
t0 = table('clean', lambda r: (None, None, V11), 1); test('clean: no failure', t0.sum() == 0)
t1 = table('opposite potential .20', dis(.2, 'opposite'), NS); test('opposite potential: no failure', t1.sum() == 0)
t2 = [table(f'same potential {W:.2f}', dis(W, 'same'), NS) for W in (.01, .05, .2)]
t3 = [table(f'independent potential {W:.2f}', dis(W, 'ind'), NS) for W in (.01, .05, .2)]
table('layer 2 wider, exp(-.25 q)', lambda r: (None, None, V11, thick(.25)), 1); table('layer 2 wider, exp(-q)', lambda r: (None, None, V11, thick(1.0)), 1)
r = [run(d, None, None, V11, sign=-1.0) for d in ds]; test('control: attraction between the layers breaks the sign of the pair weight at every distance', min(x['S'] for x in r) > 0)
test('control: equal potential .20 in both layers breaks at least one statement', t2[2].sum() > 0)
# mixing with the next Landau level: n = 0, 1 in both layers, distance of the levels 1/lam
def mixing(D, N, ds, lams, sectors, full):
    n = 2*D; Q = quads(n, D); K0 = D*(D-1)//2 % D; V11 = V2_torus(D, coul(0), nl=2); cyc = np.diag(np.repeat([0., 1.], D)); a = np.sqrt(2*np.pi*D)
    secs = {(k, K): basis(D, *k, K, nl=2) for k in sectors for K in range(D)}; pats = {k: pattern(s, Q) for k, s in secs.items()}
    kin = {k: one_body(s, cyc, 0)+one_body(s, cyc, n) for k, s in secs.items()}; fb = basis(D, N, N, nl=2); ob = Obs(n, N, N) if full else None; res = []
    for d in ds:
        a0 = amp(Q, n, V11, V2_torus(D, coul(d), nl=2))
        for lam in lams:
            e = {}
            for k in sectors:
                lv = []
                for K in range(D):
                    w, v = low(ham(secs[k, K], pats[k, K], a0)+kin[k, K]/lam); lv.append((w[0], K, v[:, 0]))
                    if k == (N, N) and K == K0: w2 = w[1]
                lv.sort(key=lambda x: x[0]); e[k] = lv[0][0]
                if k == (N, N): K1, g, psi = lv[0][1], min(lv[1][0], w2)-lv[0][0], lv[0][2]
            txt = f'  levels 0,1 D={D} d {d} mixing {lam}: momentum {K1} (111: {K0}), next level +{g:.1e}'; row = [K1 == K0]
            if full:
                v = np.zeros(len(fb), complex); v[np.searchsorted(fb, secs[(N, N), K1])] = psi; G, n1, n2 = ob(v); S = []
                for s in range(-3, 4):
                    for t in range(-3, 4):
                        if s or t:
                            qx, qy = 2*np.pi*s/a, 2*np.pi*t/a; q2 = qx*qx+qy*qy
                            F = np.exp(-q2/4)*np.array([[1, 1j*(qx+1j*qy)/2**.5], [1j*(qx-1j*qy)/2**.5, 1-q2/2]]); W = np.kron(F, np.array([[1]])) if D == 1 else np.kron(F, weyl_lift(D, s, t)); S.append(s12(G, n1, n2, W))
                mu = e[N, N+1]+e[N-1, N]-e[N, N]-e[N-1, N+1]; txt += f', S12 from {min(S):.3f} to {max(S):+.1e}, mixed term {mu:+.4f}'; row += [max(S) < 1e-9, mu > 0]
            print(txt, flush=True); res.append(row)
    guard(); return res
def weyl_lift(D, s, t):
    W = np.zeros((D, D), complex)
    for j in range(D): W[(j+t) % D, j] = np.exp(-1j*np.pi*s*(2*j+t)/D)
    return W
m = mixing(4, 2, [.5, 1, 1.5, 2, 3], [.01, .5, 1, 2], [(2, 2), (2, 3), (1, 2), (1, 3)], True)
print('mixing runs in which momentum, sign of S12, mixed term hold:', np.array(m).sum(0).tolist(), 'of', len(m))
print(f'peak {peak():.0f} MB'); print('ALL PASSED' if not bad else f'{bad} FAILED'); sys.exit(bad > 0)
