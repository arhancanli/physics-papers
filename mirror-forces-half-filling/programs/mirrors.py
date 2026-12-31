#!/usr/bin/env python3
"""Small-cluster controls for "Reflection positivity and doping exclude each other when charge crosses the mirror".
All numbers are ordinary floating point; they test the theorems and prove nothing.

A mirror is Theta(A) = phi(U conj(A) U*), phi = the copy of the left cell on the right, U any unitary of the cell
(even or odd in the fermion number for electrons).  K_ij = omega(m_i Theta(m_j)) (times i for odd m_i, m_j).
Reflection positivity <=> K is Hermitian and >= 0.  dist(U) = distance of K to that cone (Frobenius norm).
search() minimises dist over ALL mirrors of this kind: near 0 = a mirror exists, clearly above 0 = none was found."""
import sys, itertools, resource
import numpy as np
from scipy.optimize import minimize
from scipy.linalg import expm
rng = np.random.default_rng(20270101)
ok_all = True
def report(name, ok, text):
    global ok_all; ok_all &= bool(ok)
    print(f"{'ok    ' if ok else 'BROKEN'} {name}: {text}", flush=True)
def kron(*a):
    r = np.eye(1)
    for x in a: r = np.kron(r, x)
    return r
def gibbs(H, beta):
    w, v = np.linalg.eigh(H); w = np.exp(-beta*(w-w[0])); return (v*w)@v.conj().T/w.sum()
class Pair:
    """Cell operators m[j] (orthonormal for the normalised trace), copies left[j], right[j], parity odd[j]."""
    def __init__(s, m, left, right, odd):
        s.m = np.array(m, complex); s.d = s.m.shape[1]; s.odd = np.array(odd, bool)
        s.left, s.right = left, right
        s.phase = np.where(s.odd, 1j, 1); s.same = s.odd[:, None] == s.odd[None, :]
    def G(s, rho):
        Rr = np.array([(r@rho).T.ravel() for r in s.right]); return np.array([l.ravel() for l in s.left])@Rr.T
    def T(s, U):
        t = np.einsum('ab,jbc,dc->jad', U, s.m.conj(), U.conj(), optimize=True)
        return s.m.conj().reshape(len(s.m), -1)@t.reshape(len(s.m), -1).T/s.d
    def K(s, G, U): return np.where(s.same, (G@s.T(U))*s.phase[:, None], 0)
def dist(K):
    a = (K-K.conj().T)/2; w = np.linalg.eigvalsh((K+K.conj().T)/2)
    return np.sqrt(np.sum(np.abs(a)**2)+np.sum(np.minimum(w, 0)**2)), w[0], np.abs(a).max()
def herm(p, d):
    h = np.zeros((d, d), complex); iu = np.triu_indices(d, 1); k = len(iu[0])
    h[iu] = p[:k]+1j*p[k:2*k]; h = h+h.conj().T; h[np.arange(d), np.arange(d)] = p[2*k:2*k+d]; return h
def search(pair, G, make, npar, starts=24):
    best = 9.
    for _ in range(starts):
        f = lambda p: dist(pair.K(G, make(p)))[0]**2
        r = minimize(f, rng.normal(size=npar)*1.5, method='BFGS', options=dict(maxiter=400, gtol=1e-11))
        best = min(best, np.sqrt(max(r.fun, 0)))
        if best < 1e-6: break
    return best
one = np.eye(2); a = np.array([[0, 1.], [0, 0]]); Z = np.diag([1., -1.]); nn = a.T@a
site = [one, np.sqrt(2)*a, np.sqrt(2)*a.T, 2*nn-one]
def comm(x, y): return x@y-y@x

# ---------- 1. electrons: one cell with two orbitals on each side, modes 0,1 | 2,3
c = [kron(*([Z]*j+[a]+[one]*(3-j))) for j in range(4)]
cc = [kron(a, one), kron(Z, a)]
def mono(cs, s):
    r = np.eye(len(cs[0]))
    for x, k in zip(cs, s): r = r@[np.eye(len(x)), np.sqrt(2)*x, np.sqrt(2)*x.T, 2*x.T@x-np.eye(len(x))][k]
    return r
S = list(itertools.product(range(4), repeat=2)); odd = [sum(k in (1, 2) for k in s) % 2 == 1 for s in S]
el = Pair([mono(cc, s) for s in S], [mono(c[:2], s) for s in S], [mono(c[2:], s) for s in S], odd)
def phi(A): co = np.einsum('jab,ab->j', el.m.conj(), A)/4; return sum(x*r for x, r in zip(co, el.right))
def phiL(A): co = np.einsum('jab,ab->j', el.m.conj(), A)/4; return sum(x*r for x, r in zip(co, el.left))
nc = sum(x.T@x for x in cc); NL, NR = phiL(nc), phi(nc); N = NL+NR
ph = (cc[0]+cc[0].T)@(cc[1]+cc[1].T)                       # exchanges particles and holes in the cell
h1 = herm(rng.normal(size=4), 2); rot = expm(1j*sum(h1[i, j]*cc[i].T@cc[j] for i in (0, 1) for j in (0, 1)))
U0 = rot@ph; Th = lambda A, U=U0: phi(U@A.conj()@U.conj().T)
hL = herm(rng.normal(size=16), 4)*(np.diag(nc)[:, None] == np.diag(nc)[None, :])
H = phiL(hL)+Th(hL)
for _ in range(2):
    g = rng.normal(size=2)+1j*rng.normal(size=2); C = g[0]*cc[0]+g[1]*cc[1]
    for X in (C, C.conj().T): H = H-0.5*1j*phiL(X)@Th(X)
report("electrons, model", np.abs(H-H.conj().T).max() < 1e-12 and np.abs(comm(N, H)).max() < 1e-12 and np.abs(comm(NL, H)).max() > .1,
       "H Hermitian, N conserved, charge crosses; complex hopping, random interaction, mirror mixes the two orbitals")
rho = gibbs(H, 1.); d, lo, asy = dist(el.K(el.G(rho), U0)); s = np.trace(N@rho).real
report("electrons, half filling, given mirror", d < 1e-12 and lo > 1e-9, f"smallest eigenvalue {lo:+.2e}, asymmetry {asy:.0e}, electrons per pair of cells {s:.12f} (theorem: 2)")
def even(p):
    e = np.array([0, 3]); o = np.array([1, 2]); U = np.zeros((4, 4), complex)
    U[np.ix_(e, e)] = expm(1j*herm(p[:4], 2)); U[np.ix_(o, o)] = expm(1j*herm(p[4:], 2)); return U
flip = cc[0]+cc[0].T
b = min(search(el, el.G(rho), even, 8), search(el, el.G(rho), lambda p: even(p)@flip, 8))
report("electrons, half filling, search", b < 1e-5, f"distance to positivity {b:.1e}: the search finds a mirror")
rmu = gibbs(H-0.5*N, 1.); G = el.G(rmu); s = np.trace(N@rmu).real
b1, b2 = search(el, G, even, 8), search(el, G, lambda p: even(p)@flip, 8)
report("electrons, doped, search (must fail)", min(b1, b2) > 1e-3, f"electrons per pair {s:.4f}; best distance over even mirrors {b1:.4f}, odd mirrors {b2:.4f}")

# ---------- 2. hard-core bosons, ring 0-1-2-3, left {0,1}, right {3,2}
bb = [kron(*[a if k == j else one for k in range(4)]) for j in range(4)]
def on(x, j, L=4): return kron(*[x if k == j else one for k in range(L)])
SS = list(itertools.product(range(4), repeat=2))
hc = Pair([kron(site[i], site[j]) for i, j in SS], [on(site[i], 0)@on(site[j], 1) for i, j in SS], [on(site[i], 3)@on(site[j], 2) for i, j in SS], [0]*16)
ring = -sum(bb[j].T@bb[(j+1) % 4]+bb[(j+1) % 4].T@bb[j] for j in range(4)); NB = sum(x.T@x for x in bb)
su = lambda p: kron(expm(1j*herm(np.r_[p[:3], 0], 2)), expm(1j*herm(np.r_[p[3:], 0], 2)))
sx = np.array([[0, 1.], [1, 0]]); G0 = hc.G(gibbs(ring, 1.)); r7 = gibbs(ring-.7*NB, 1.); G7 = hc.G(r7)
d, lo, asy = dist(hc.K(G0, kron(sx, sx))); report("ring of 4, half filling, n -> 1-n", d < 1e-12, f"smallest eigenvalue {lo:+.2e}")
d, lo, asy = dist(hc.K(G0, np.eye(4))); report("ring of 4, n -> n (must fail)", d > 1e-2, f"distance {d:.3f}, smallest eigenvalue {lo:+.3f}")
b = search(hc, G0, su, 6); report("ring of 4, half filling, search", b < 1e-5, f"distance {b:.1e}")
b = search(hc, G7, su, 6); report("ring of 4, doped, search (must fail)", b > 1e-3, f"density {np.trace(NB@r7).real/4:.4f}, best distance {b:.4f}")

# ---------- 3. mirror through a site: chain 0-2-1, strict halves {0} and {1}
t = [on(a, j, 3) for j in range(3)]; ch = -sum(t[i].T@t[2]+t[2].T@t[i] for i in (0, 1)); N3 = sum(x.T@x for x in t)
ps = Pair(site, [on(x, 0, 3) for x in site], [on(x, 1, 3) for x in site], [0]*4); u1 = lambda p: expm(1j*herm(np.r_[p, 0], 2))
b0 = search(ps, ps.G(gibbs(ch, 2.)), u1, 3); r = gibbs(ch-.7*N3, 2.); b7 = search(ps, ps.G(r), u1, 3)
report("mirror through a site, half filling, search", b0 < 1e-5, f"distance {b0:.1e}")
report("mirror through a site, doped, search (must fail)", b7 > 1e-3, f"density {np.trace(N3@r).real/3:.4f}, best distance {b7:.4f}")

# ---------- 4. two densities: mixture of product states with densities r and 1-r, mean one half
for r in (.8,):
    p = lambda x: kron(*[np.diag([1-x, x])]*4); mix = (p(r)+p(1-r))/2; K = hc.K(hc.G(mix), kron(sx, sx)); d, lo, asy = dist(K)
    report("mixture of densities 0.8 and 0.2 (must fail)", lo < -(r-.5)**2, f"mean {np.trace(NB@mix).real/4:.3f}, smallest eigenvalue {lo:+.3f} (theorem: below {-(r-.5)**2:+.3f})")

# ---------- 5. a species d that does not cross next to b that does: W = 2 n_d + 1 is not a number
mm = [kron(x, y) for x in site for y in site]; two = Pair(mm, [np.kron(x, np.eye(4)) for x in mm], [np.kron(np.eye(4), x) for x in mm], [0]*16)
B, D = kron(a, one), kron(one, a); I4 = np.eye(4); nb, nd = B.T@B, D.T@D
hl = -.9*nd+1.3*(nb-.5*I4)@nd; hr = -.9*nd-1.3*(nb-.5*I4)@nd
H2 = np.kron(hl, I4)+np.kron(I4, hr)-(np.kron(B.T, B)+np.kron(B, B.T)); r = gibbs(H2, 1.5); U = kron(sx, one)
G = two.G(r); K = two.K(G, U); d, lo, asy = dist(K); W = 2*nd+I4
ad = np.array([[np.vdot(x, comm(W, y))/4 for y in mm] for x in mm])       # matrix of [W, .]
dens = np.trace(r@(np.kron(nb+nd, I4)+np.kron(I4, nb+nd))).real; bd = np.trace(r@(np.kron(nb, I4)+np.kron(I4, nb))).real
report("species that does not cross", d < 1e-12 and np.abs(ad.T@K).max() < 1e-12 and np.abs(ad).max() > .5,
       f"positive; omega([W,Y]Theta(X)) = 0 up to {np.abs(ad.T@K).max():.0e} although [W,Y] != 0; b per pair {bd:.10f} (theorem: 1), all particles {dens:.4f} (free)")
q = rng.normal(size=(16, 16)); rr = q@q.T; ntot = np.diag(np.kron(nb+nd, I4)+np.kron(I4, nb+nd)); rr = rr*(ntot[:, None] == ntot[None, :]); rr /= np.trace(rr)
v = np.abs(ad.T@two.K(two.G(rr), U)).max(); report("same identity for a random charge-invariant state (must fail)", v > 1e-3, f"largest entry {v:.3f}")

# ---------- 6. bosons with at most p per site, ordinary hopping between two sites, mean number tuned to p/2
for p in (1, 2, 3):
    b = np.diag(np.sqrt(np.arange(1, p+1)), 1); I = np.eye(p+1); n = np.diag(np.arange(p+1.))
    H = -(np.kron(b.T, b)+np.kron(b, b.T)); Nt = np.kron(n, I)+np.kron(I, n); lo_, hi_ = -20., 20.
    for _ in range(80):
        mu = (lo_+hi_)/2; r = gibbs(H-mu*Nt, .7)
        if np.trace(Nt@r).real < p: lo_ = mu
        else: hi_ = mu
    E = [np.sqrt(p+1.)*np.outer(I[i], I[j]) for i in range(p+1) for j in range(p+1)]
    P = Pair(E, [np.kron(x, I) for x in E], [np.kron(I, x) for x in E], [0]*len(E))
    v = search(P, P.G(r), lambda x: expm(1j*herm(x, p+1)), (p+1)**2, 12)
    report(f"at most {p} boson(s) per site at mean {p}/2"+("" if p == 1 else " (must fail)"), v < 1e-5 if p == 1 else v > 1e-4, f"best distance {v:.1e}")

# ---------- 7. order-reversing mirror: covariance across a bond at high temperature
be = .05; mu = .7/be; r = gibbs(ring-mu*NB, be); x, y = bb[1].T@bb[1], bb[2].T@bb[2]; e = lambda A: np.trace(A@r).real
cov = e(x@y)-e(x)*e(y); f = -(be*e(x)*(1-e(x)))**2
report("order-reversing mirror, high temperature", cov < 0 and abs(cov/f-1) < .01, f"density {e(x):.3f}, covariance {cov:.4e}, formula {f:.4e}")
pk = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)
print(f"peak memory {pk:.0f} MB"); print("RESULT", "ALL PASSED" if ok_all else "FAILED"); sys.exit(0 if ok_all else 1)
