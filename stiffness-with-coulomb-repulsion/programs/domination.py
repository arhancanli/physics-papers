"""Torus 4 x 2 x 2 (16 sites, 48 bonds, all particle numbers): lowest energy with fluxes, shifts and static charges at the same time.
Then the twist: the inequality (domination + measured state) for the exact lowest state of the twisted system."""
import numpy as np, itertools
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import eigsh, LinearOperator
from common import check, must_fail, end, memory
rng = np.random.default_rng(11); Ls = (4, 2, 2); sites = list(itertools.product(*map(range, Ls))); ix = {s: i for i, s in enumerate(sites)}; n = 16; dim = 1 << n
pos = np.array(sites, float); par = np.array([(-1)**sum(s) for s in sites]); mu = .7
img = np.array(list(itertools.product(range(-9, 10), range(-18, 19), range(-18, 19))), float)*np.array(Ls)
def ker(z):
    d = np.linalg.norm(img+z, axis=1); d = d[(d > 1e-9) & (d < 34/mu)]; return np.sum(np.exp(-mu*d)/d)
V = np.array([[ker(p-q) for q in pos] for p in pos]); al = -float(par@V@par)/n; Vh = V+al*np.eye(n)
print('alpha %.5f, smallest eigenvalue of V+alpha %.1e' % (al, np.linalg.eigvalsh(Vh)[0]))
bonds = [(i, ix[tuple((s[k]+(k == j)) % Ls[k] for k in range(3))], j) for i, s in enumerate(sites) for j in range(3)]
st = np.arange(dim); occ = np.array([(st >> i) & 1 for i in range(n)], dtype=np.int8)
def energy(A, xi=None, h=None, r=1., nu=.5, ql=None, bad=None, vec=False, qb=None):
    """ql: charges on the bonds at v+s e_j/3 as list (site, place, charge); bad: mask of bad cells with static charge qb"""
    good = np.ones(n, bool) if bad is None else ~bad; h = np.zeros(n) if h is None else h
    diag = np.zeros(dim); R = occ-nu
    if bad is not None: R = np.where(bad[:, None], qb[:, None], R)
    Vr = Vh@R; diag += r/2*np.einsum('ic,ic->c', R, Vr)-r*al/2*np.sum(R*R, 0)-r*(h@Vr)+r/2*(h@Vh@h); del Vr
    if ql:
        phi = np.array([sum(q*ker(p-z) for _, z, q in ql) for p in pos]); diag += r*(phi@(R-h[:, None]))+r/2*sum(q1*q2*ker(z1-z2) for _, z1, q1 in ql for _, z2, q2 in ql)
    del R
    hx = np.zeros((n, n), complex); lin = np.zeros(n, complex)          # hops e^{iA} S_x* S_y; linear term: sum lin_x S_x + h.c. in H
    for k, (x, y, j) in enumerate(bonds):
        if not (good[x] and good[y]): continue
        hx[x, y] += np.exp(1j*A[k]); hx[y, x] += np.exp(-1j*A[k])
        if xi is not None: lin[x] -= np.conj(xi[k]); lin[y] += np.conj(xi[k])*np.exp(1j*A[k]); diag += abs(xi[k])**2
    pairs = [(x, y, hx[x, y]) for x in range(n) for y in range(x) if hx[x, y] != 0]
    sel = [(st[(occ[x] == 0) & (occ[y] == 1)], (1 << x) ^ (1 << y), c) for x, y, c in pairs]; sel = [(s.astype(np.int32), f, c) for s, f, c in sel]
    sl = [(st[occ[x] == 1].astype(np.int32), 1 << x, c) for x, c in enumerate(lin) if c != 0]
    def mv(v):
        v = v.ravel(); w = diag*v
        for s, f, c in sel: w[s ^ f] -= c*v[s]; w[s] -= np.conj(c)*v[s ^ f]
        for s, f, c in sl: w[s ^ f] += c*v[s]; w[s] += np.conj(c)*v[s ^ f]
        return w
    e, u = eigsh(LinearOperator((dim, dim), mv, dtype=complex), k=1, which='SA', tol=1e-9, ncv=14, v0=np.ones(dim, complex)); memory()
    return (e[0], u[:, 0]) if vec else e[0]
B = len(bonds); Z = np.zeros(B); lo = {}
for r in (1., 2.07):
    E0 = energy(Z, r=r); d = []
    for t in range(6):
        A = rng.uniform(-np.pi, np.pi, B)*(t % 3 > 0); xi = (rng.normal(size=B)+1j*rng.normal(size=B))*(.15, .4)[t % 2]; h = rng.normal(size=n)*(.05, .3, .8)[t % 3]+(t == 4)*.7*par
        d.append(energy(A, xi, h, r)-E0)
    A = np.array([(np.pi/4, 0, 0)[j] for _, _, j in bonds]); d.append(energy(A, .02*np.ones(B), .02*rng.normal(size=n), r)-E0)
    wave = np.cos(np.pi/2*pos[:, 0]+.3); A = .1*rng.normal(size=B); d.append(energy(A, .1*np.array([wave[x]-np.exp(1j*A[k])*wave[y] for k, (x, y, j) in enumerate(bonds)]), .1*wave, r)-E0)      # long waves, small
    check('fluxes, shifts and static charges together, r = %.2f' % r, min(d) > -1e-7, 'E-E0 = '+' '.join('%.3f' % x for x in d))
h = .3*np.cos(np.pi/2*pos[:, 0]); e0 = energy(Z, r=-1.5); must_fail('attraction', min(energy(Z, h=k*h, r=-1.5)-e0 for k in (1, 4)) < -1e-3)
E0 = energy(Z, r=1., nu=3/8); E1 = energy(Z, h=np.full(n, .125), r=1., nu=3/8); must_fail('background of density 3/8', E1 < E0-1e-3, 'E-E0 = %.4f' % (E1-E0))
# defects: lowest energy >= sum of the energies per cell of the mirrored configurations, with h: the linear term is there
def place(s, j, sg): z = np.array(s, float); z[j] += sg/3; return z
def conf(cells, h):
    """cells[v] = (bad?, static charge, (q1,q2,q3)); signs of the places are +"""
    ql = [(i, place(s, j, 1), cells[i][2][j]) for i, s in enumerate(sites) for j in range(3) if cells[i][2][j]]
    bad = np.array([c[0] for c in cells]); return dict(h=h, ql=ql, bad=bad if bad.any() else None, qb=np.array([c[1] for c in cells], float))
memo = {}
def uniform(c, hv, r):
    key = (c, round(hv, 9) if any(c[2]) else 0, r)
    if key not in memo:
        ql = [(i, place(s, j, (-1)**s[j]), par[i]*c[2][j]) for i, s in enumerate(sites) for j in range(3) if c[2][j]]
        bad = np.full(n, c[0]); memo[key] = energy(Z, r=r, h=key[1]*par, ql=ql, bad=bad if c[0] else None, qb=par*c[1])/n
    return memo[key]
good = (False, 0., (0, 0, 0)); mg = []
for t in range(3):
    cells = [good]*n; h = np.zeros(n)
    cells[3] = (False, 0., (1, 0, 0)); h[3] = (.0, .5, -.5)[t]; cells[9] = (True, (1.5, .5, -.5)[t], (0, 0, 0))
    if t: cells[12] = (False, 0., (0, -1, 1)); h[5] = .4
    A = rng.uniform(-np.pi, np.pi, B)*(t > 0); xi = .2*rng.normal(size=B)*(t > 1)
    mg.append(energy(A, xi, r=1., **conf(cells, h))-sum(uniform(c, hv, 1.) for c, hv in zip(cells, h)))
check('the same with broken cells and charged bonds', min(mg) > -1e-7, ' '.join('%.3f' % x for x in mg))
# the twist
best = []; over = []
for r in (0., 1., 2.07):
    E0, u0 = energy(Z, r=r, vec=True); line = []; Tx = sum(2*np.vdot(np.where(occ[x] == 1, u0[st ^ (1 << x) ^ (1 << y)], 0)*(occ[y] == 0), u0).real for x, y, j in bonds if j == 0)
    for phi in (np.pi/4, np.pi/2, np.pi):
        A = np.array([phi/4*(j == 0) for _, _, j in bonds]); e, u = energy(A, r=r, vec=True)
        Sd = [np.where(occ[x] == 0, u[st ^ (1 << x)], 0) for x in range(n)]; Su = [np.where(occ[x] == 1, u[st ^ (1 << x)], 0) for x in range(n)]      # S_x u, S_x* u
        C = np.array([[(np.vdot(Sd[x], Sd[y])+np.vdot(Su[y], Su[x]))/2 for x in range(n)] for y in range(n)])        # C_yx = <{S_y,S_x*}>/2
        hA = np.zeros((n, n), complex)
        for k, (x, y, j) in enumerate(bonds): hA[x, y] += np.exp(1j*A[k]); hA[y, x] += np.exp(-1j*A[k])
        D = 6*np.eye(n)-hA; T = np.trace(hA@C).real; w = np.abs(u)**2; R = occ-.5; Wrr = r/2*w@np.einsum('ic,ic->c', R, (V-np.diag(np.diag(V)))@R)
        if abs(e+T-Wrr-r*V[0, 0]*n/8) > 1e-6: check('energy of the twisted state from its matrix', False, e+T-Wrr-r*V[0, 0]*n/8)
        ew, ev = np.linalg.eigh(D); m = -1e9
        for s in np.linspace(.01, .99, 50):
            k = (1-np.sqrt(1-s))/np.sqrt(s); wk = (1-k*k)/(1+k*k); price = (1-(1+k*k)**-2)*T-(1-wk*wk)*Wrr; Cp = (ev.conj().T@C@ev).real; gain = 0
            for q in range(n):
                a = np.sqrt(s)*(Cp[q, q]/(1+k*k)+k*k/2/(1+k*k)); b = s*Cp[q, q]+1-s/2; gain += max(ew[q], 0)*a*a/b
            m = max(m, gain-price)
        line.append((phi, e-E0, m)); best.append(e-E0-m); over.append(Tx*(1-np.cos(phi/4))-(e-E0))
        lo[r, phi] = e-E0
    print('   r = %.2f: twist, E(twist)-E(0), best lower bound from one measurement:' % r, '; '.join('%.3f %.4f %.4f' % l for l in line))
check('domination applied to the measured state is never violated', min(best) > -1e-7, 'smallest distance %.4f' % min(best))
check('upper bound from the untwisted state', min(over) > -1e-7, 'smallest distance %.4f' % min(over))
check('a twist costs energy; the cost falls with the repulsion', all(lo[0., p] > lo[1., p] > lo[2.07, p] > 0 for p in (np.pi/4, np.pi/2, np.pi)))
Ac = np.array([np.pi/4*(j == 0) for _, _, j in bonds]); c60 = energy(Ac, r=60.)-energy(Z, r=60.)
must_fail('stiffness in a charge crystal, r = 60', c60 < .02*lo[1., np.pi], 'E(pi)-E(0) = %.5f' % c60)
end()
