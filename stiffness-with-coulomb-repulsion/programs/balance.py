"""The whole balance of Section 5 on a torus 4 x 2 with random flux (8 sites, two blocks of 4, all particle numbers), nothing neglected:
measurement and rotation for a finite time, records combined with time-dependent weights, both moments, all energies."""
import numpy as np, itertools, sys
from common import check, must_fail, end, memory
rng = np.random.default_rng(5); L = (4, 2); sites = list(itertools.product(*map(range, L))); ix = {s: i for i, s in enumerate(sites)}; n = 8; d = 1 << n; z2 = 4
blk = np.array([s[0]//2 for s in sites]); m = 4; mu = .6; par = np.array([(-1)**sum(s) for s in sites])
im = np.array(list(itertools.product(range(-15, 16), range(-30, 31))), float)*np.array(L)
def ker(z): q = np.hypot(*(im+z).T); q = q[q > 1e-9]; return np.sum(np.exp(-mu*q)/q)
P = np.array(sites, float); V = np.array([[ker(p-q) for q in P] for p in P]); al = -float(par@V@par)/n; Vh = V+al*np.eye(n)
st = np.arange(d); occ = np.array([(st >> i) & 1 for i in range(n)]); rho = occ-.5
bonds = [(i, ix[tuple((s[k]+(k == j)) % L[k] for k in range(2))]) for i, s in enumerate(sites) for j in range(2)]
S = []
for x in range(n): M = np.zeros((d, d)); c = st[occ[x] == 1]; M[c ^ (1 << x), c] = 1; S.append(M)
def hmat(A):
    h = np.zeros((n, n), complex)
    for a, (x, y) in zip(A, bonds): h[x, y] += np.exp(1j*a); h[y, x] += np.exp(-1j*a)
    return h
def Ham(A, r):
    h = hmat(A); H = np.diag((r/2*np.einsum('ic,ij,jc->c', rho, Vh, rho)-r*al*n/8).astype(complex))
    for x in range(n):
        for y in range(n):
            if h[x, y] != 0: c = st[(occ[y] == 1) & (occ[x] == 0)]; H[c ^ (1 << x) ^ (1 << y), c] -= h[x, y]
    return H
Ff = lambda u: (lambda v: (np.sqrt(v)-np.sqrt(1-v))/(np.sqrt(v)+np.sqrt(1-v)))(np.clip(u, 0, 1)); f = lambda u: 2/(1+2*np.sqrt(np.clip(u*(1-u), 0, 1)))
Rn = np.array([0 if k in (0, m) else k*(m-k)/(m-1)*(f(k/(m-1))-f((k-1)/(m-1))) for k in range(m+1)])
NB = [sum(occ[x] for x in range(n) if blk[x] == b) for b in (0, 1)]
def run(A, r, rot, nt=16, b=.09, sm=.9, simple=None, pert=None):
    H = Ham(A, r); e, U = np.linalg.eigh(H); E0 = np.linalg.eigvalsh(Ham(0*A, r))[0]; om = np.outer(U[:, 0], U[:, 0].conj()); h = hmat(A); D = z2*np.eye(n)-h
    shape = np.where(blk == 0, 1., .6); q = .95*np.linalg.eigvalsh(np.diag(shape**-.5)@D@np.diag(shape**-.5))[0]      # W <= Delta_A
    W = q*shape; gam = b*W if simple is None else simple[0]*shape; ze = 1e-3; lam = lambda s: np.exp(s*gam/2)
    F = [Ff((NB[blk[x]]-occ[x])/(m-1)) if rot else np.zeros(d) for x in range(n)]; K = []; out = np.zeros(d)
    for x in range(n):
        N = NB[blk[x]]-occ[x]; a = [np.sqrt(gam[x]/2)*np.where(occ[x] == 1, 1-F[x], 1+F[x])]
        if rot: a.append(np.sqrt(gam[x])*np.where(occ[x] == 1, np.sqrt(np.maximum(Rn[np.minimum(N+1, m)], 0)/(N+1)), np.sqrt(np.maximum(-Rn[N], 0)/np.maximum(m-N, 1))))
        # jumps of opposite direction are different operators: no coherence between occupied and empty x
        same = (occ[x][:, None] == occ[x][None, :]); K.append(sum(np.outer(v, v) for v in a)*same); out += sum(v*v for v in a)
    dec = .5*(out[:, None]+out[None, :])
    def G(O): return sum((K[x]*O[np.ix_(st ^ (1 << x), st ^ (1 << x))] for x in range(n)), -dec*O)
    def Gd(w): return sum(((K[x]*w)[np.ix_(st ^ (1 << x), st ^ (1 << x))] for x in range(n)), -dec*w)
    def step(g, X, t):
        k1 = g(X); k2 = g(X+t/2*k1); k3 = g(X+t/2*k2); return X+t/6*(k1+2*k2+2*k3+g(X+t*k3))
    dt = sm/nt; Sy = [[s] for s in S]
    for y in range(n):
        for i in range(nt): Sy[y].append(step(G, Sy[y][-1], dt))
    Sy = [np.array(a, dtype=np.float32) for a in Sy]; memory(280)
    rhos = [om]
    for i in range(nt): rhos.append(step(Gd, rhos[-1], dt))               # rhos[i]: state after time i dt; sigma = sm - i dt
    price = np.trace((rhos[-1]-om)@H).real; drift = [abs(np.sum(np.diag(rhos[-1]-om).real*NB[k])) for k in (0, 1)]
    sig = np.arange(nt+1)*dt; wt = np.ones(nt+1)*dt; wt[1:-1:2] *= 4/3; wt[2:-1:2] *= 2/3; wt[[0, -1]] /= 3        # Simpson
    Pm = D+ze*np.eye(n); zz = W/2; R = [np.eye(n, dtype=complex)]; ks = []
    def k_of(s): l = lam(s); Um = l[:, None]*Pm*l[None, :]-np.diag(s*W*l*l); return np.linalg.solve(Um, np.diag(l*l*zz).astype(complex))-np.diag(gam/2)
    for i in range(nt): k1 = -R[-1]@k_of(sig[i]); k2 = -(R[-1]+dt/2*k1)@k_of(sig[i]+dt/2); k3 = -(R[-1]+dt/2*k2)@k_of(sig[i]+dt/2); k4 = -(R[-1]+dt*k3)@k_of(sig[i+1]); R.append(R[-1]+dt/6*(k1+2*k2+2*k3+k4))
    Th = [R[i]@k_of(sig[i])/lam(sig[i])[None, :] for i in range(nt+1)]
    if simple is not None: Th = [simple[1]*np.eye(n, dtype=complex)/lam(x)[None, :] for x in sig]
    if pert is not None: Th = [t+pert*abs(t).max() for t in Th]
    first = second = 0; noise = 0; c_ce = c_e = c_com = 0; hoprice = 0; diagC = []
    for i in range(nt+1):
        w = rhos[nt-i]; l = lam(sig[i]); Pt = Pm@Th[i]
        plain = np.array([.5*(w@S[u].T+S[u].T@w) for u in range(n)]); com = np.array([-.5*(w@(F[u][:, None]*S[u].T)-(F[u][:, None]*S[u].T)@w) for u in range(n)])
        g = lambda Ku, j: np.array([[np.sum(Sy[y][j].T*Ku[u]) for u in range(n)] for y in range(n)])
        gp = [g(plain, j) for j in range(i+1)]; gc = [g(com, j) for j in range(i+1)]; C0, ce = gp[0], gc[0]
        dm = [np.exp(-gam*sig[j]/2)[:, None] for j in range(i+1)]
        iw = np.ones(i+1)*dt
        if i == 0: iw[:] = 0
        elif i % 2 == 0: iw[1:-1:2] *= 4/3; iw[2:-1:2] *= 2/3; iw[[0, -1]] /= 3
        elif i == 1: iw[:] = dt/2
        else: iw[:] = 0; iw[0] += 3*dt/8; iw[1] += 9*dt/8; iw[2] += 9*dt/8; iw[3] += 3*dt/8+(dt/3 if i > 3 else 0); iw[4:-1:2] = 4*dt/3; iw[5:-1:2] = 2*dt/3; iw[-1] = dt/3 if i > 3 else 3*dt/8
        def moments(g_):                       # 2 Re first - second (two different times) for a given table g_[j]_{y,u}
            a = 2*np.sum(np.conj(Pt)*g_[i]).real      # sum_{y,u} conj(P Theta)_{yu} E[conj(w_u) S_y]
            Q = sum(iw[i-j]*(Th[i-j]@g_[j]) for j in range(i+1)); return a, 2*np.sum(np.conj(Pt)*Q).real
        t = [moments([gp[j]+gc[j] for j in range(i+1)]), moments([dm[j]*ce for j in range(i+1)]), moments([gp[j]-dm[j]*C0 for j in range(i+1)]), moments([gc[j]-dm[j]*ce for j in range(i+1)])]
        first += wt[i]*t[0][0]; second += wt[i]*t[0][1]; c_ce += wt[i]*(t[1][0]-t[1][1]); c_e += wt[i]*(t[2][0]-t[2][1]); c_com += wt[i]*(t[3][0]-t[3][1])
        noise += wt[i]*.5*np.sum(np.conj(Th[i])*(Pm@Th[i])/gam[None, :]).real; hoprice += wt[i]*.5*np.trace(C0@(gam[:, None]*h+h*gam[None, :])).real
    Rt = [np.linalg.inv(Pm-np.diag(s*W)) for s in sig]
    I = sum(wt[i]*(.5*np.sum(W+sig[i]*gam*W)-.5*(z2+ze)*gam.sum()-.5*np.sum((zz*zz*np.diag(Rt[i]).real-zz*gam+gam*gam/4*np.diag(np.linalg.inv(Rt[i])).real)/gam)) for i in range(nt+1))
    gain = first-second-noise; marg = e[0]-E0+price-gain+.25*ze*n
    return dict(margin=marg, E=e[0]-E0, price=price, gain=gain, ideal=I, rest=gain-hoprice-I, ce=c_ce, e=c_e, com=c_com, drift=max(drift), sumW=W.sum()*sm, coul=price-hoprice, noise=noise)
if __name__ == '__main__':
    A = rng.uniform(-.9, .9, len(bonds)); marg = []
    a = run(A, 1., False); b = run(A, 1., True)
    print('   without rotation:', ' '.join('%s %.5f' % t for t in a.items())); print('   with rotation:   ', ' '.join('%s %.5f' % t for t in b.items()))
    check('without rotation: both moments and the noise give the exact identity', abs(a['rest']) < 1e-4*abs(a['gain']), 'difference %.1e of %.4f' % (a['rest'], a['gain']))
    check('with rotation: the difference is exactly the three terms (record, later change of S, commutator)', abs(b['rest']-b['ce']-b['e']-b['com']) < 1e-4*abs(b['gain']), '%.6f = %.6f %+.6f %+.6f' % (b['rest'], b['ce'], b['e'], b['com']))
    check('the third term is not zero: it belongs into the estimate', abs(b['com']) > 1e-6, '%.1e' % b['com'])
    check('mean block charge fixed for a finite time', b['drift'] < 1e-10, '%.1e' % b['drift'])
    marg += [a['margin'], b['margin']]
    for t in range(6):
        A = rng.uniform(-np.pi, np.pi, len(bonds))*(.25, .6, 1)[t % 3]; X = (rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))*.15*(t % 2)
        q = run(A, (1., 3.)[t % 2], True, nt=6, b=(.09, .5, 2.)[t % 3], pert=X); marg.append(q['margin'])
    check('domination for the exact measured and rotated state, also with disturbed weights', min(marg) > 0, 'margins '+' '.join('%.3f' % x for x in marg))
    A = .03*rng.normal(size=len(bonds)); q = [run(A, r, True, nt=6, simple=(g, nu)) for r in (1., 3.) for g, nu in ((.5, .12), (1., .2), (1.5, .25))]
    check('the same with strong measurement and equal weights, where the gain is positive', min(x['margin'] for x in q) > 0 and min(x['gain'] for x in q) > 0, 'gain '+' '.join('%.3f' % x['gain'] for x in q)+'; margins '+' '.join('%.3f' % x['margin'] for x in q))
    must_fail('balance without the price of the measurement', min(x['margin']-x['price'] for x in q) < 0, '%.3f' % min(x['margin']-x['price'] for x in q))
    end()
