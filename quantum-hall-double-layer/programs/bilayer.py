"""Two Landau-level layers: exact diagonalisation with ordinary electron operators in both layers.
No particle-hole step and no matrix form is used here, so the programs test the theorem from outside.
Units: magnetic length 1, e^2/(eps l) = 1. Modes: layer 0 or 1, level 0..nl-1, orbital 0..D-1."""
import numpy as np, scipy.sparse as sp, scipy.linalg as la, scipy.sparse.linalg as sla, resource, sys
from itertools import combinations
def peak():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r/1e6 if sys.platform == 'darwin' else r/1e3
def guard():
    if peak() > 280: sys.exit('stopped: more than 280 MB')
def parity(x):
    x = x.copy()
    for s in (16, 8, 4, 2, 1): x ^= x >> s
    return 1 - 2*(x & 1)
def basis(D, N1, N2, K=None, nl=1, Lz=None):
    """sorted bit masks; K: sum of orbitals mod D (torus), Lz: sum of orbitals (sphere)"""
    n = nl*D
    def one(N):
        c = list(combinations(range(n), N))
        return np.array([sum(1 << i for i in s) for s in c], dtype=np.int64), np.array([sum(i % D for i in s) for s in c])
    a, ka = one(N1); b, kb = one(N2)
    k = ka[:, None] + kb[None, :]; m = a[:, None] + (b[None, :] << n)
    if Lz is not None: m = m[k == Lz]
    elif K is not None: m = m[k % D == K]
    return np.sort(m.ravel())
def V2_torus(D, vq, nl=1, asp=1.0, qmax=9.0):
    """<a b|V|c d> (a from c, b from d) for one pair of layers; vq(qx, qy), q = 0 left out"""
    a = np.sqrt(2*np.pi*D*asp); b = 2*np.pi*D/a; A = a*b
    S = int(qmax*a/2/np.pi)+1; T = int(qmax*b/2/np.pi)+1
    s, t = [x.ravel() for x in np.meshgrid(np.arange(-S, S+1), np.arange(-T, T+1), indexing='ij')]
    ok = (s != 0) | (t != 0); s, t = s[ok], t[ok]; qx, qy = 2*np.pi*s/a, 2*np.pi*t/b; q2 = qx**2+qy**2
    F = np.zeros((2, 2, len(s)), complex); g = np.exp(-q2/4)
    F[0, 0] = g; F[1, 1] = (1-q2/2)*g; F[1, 0] = 1j*(qx-1j*qy)/np.sqrt(2)*g; F[0, 1] = 1j*(qx+1j*qy)/np.sqrt(2)*g
    Fm = F.copy(); Fm[1, 0] *= -1; Fm[0, 1] *= -1                       # the same at -q
    v = vq(qx, qy)/A; cl = (t % D)*D + (s % D); ph = np.exp(-2j*np.pi*np.outer(np.arange(D), np.arange(D))/D)
    n = nl*D; V = np.zeros((n,)*4, complex); j = np.arange(D)
    a_, b_, c_ = np.meshgrid(j, j, j, indexing='ij'); d_ = (a_+b_-c_) % D
    for n1 in range(nl):
        for n2 in range(nl):
            for n3 in range(nl):
                for n4 in range(nl):
                    w = v*F[n1, n3]*Fm[n2, n4]
                    G = (np.bincount(cl, w.real, D*D)+1j*np.bincount(cl, w.imag, D*D)).reshape(D, D) @ ph
                    V[n1*D+a_, n2*D+b_, n3*D+c_, n4*D+d_] = G[(a_-c_) % D, (a_-d_) % D]
    return V
def V2_sphere(D, d):
    """the same on a sphere with 2S = D-1, interaction 1/sqrt(chord^2+d^2); all integrals by quadrature"""
    from scipy.special import lpmv, gammaln
    S = (D-1)/2; R = np.sqrt(S); u, w = np.polynomial.legendre.leggauss(600); u = (u+1)/2; w = w/2
    x = 1-2*u*u; wx = 4*u*w; f = 1/np.sqrt(4*R*R*u*u+d*d)
    k = np.arange(D)                                                     # orbital k = S+m
    phi = np.array([np.exp(0.5*(gammaln(D+1)-gammaln(i+1)-gammaln(D-i))-0.5*np.log(4*np.pi))*((1+x)/2)**(i/2)*((1-x)/2)**((D-1-i)/2) for i in k])
    V = np.zeros((D,)*4); vl = []
    for l in range(D):
        Vl = (2*l+1)/2*np.sum(wx*f*lpmv(0, l, x)); vl.append(Vl); Am = np.zeros((D, D))
        for a in k:
            for c in k:
                M = a-c
                if abs(M) <= l:
                    y = np.exp(0.5*(gammaln(l-abs(M)+1)-gammaln(l+abs(M)+1)))*lpmv(abs(M), l, x)*(-1.0 if M < 0 and M % 2 else 1.0)
                    Am[a, c] = 2*np.pi*np.sum(wx*phi[a]*phi[c]*y)
        V += Vl*np.einsum('ac,db->abcd', Am, Am)*(np.add.outer(k, k)[:, :, None, None] == np.add.outer(k, k)[None, None])
    return V, vl
def quads(n, D, conserve=True, sphere=False):
    """(a<b, c<d) in 2n modes with the same layers; n modes per layer"""
    out = []; lay = lambda i: i//n; mom = lambda i: (i % n) % D
    pr = list(combinations(range(2*n), 2))
    for a, b in pr:
        for c, d in pr:
            if lay(a) != lay(c) or lay(b) != lay(d): continue
            k = mom(a)+mom(b)-mom(c)-mom(d)
            if conserve and (k != 0 if sphere else k % D): continue
            out.append((a, b, c, d))
    return np.array(out)
def amp(Q, n, V11, V12, V22=None):
    V22 = V11 if V22 is None else V22
    a, b, c, d = Q.T; la_, lb = a//n, b//n; a, b, c, d = a % n, b % n, c % n, d % n
    return np.where(la_ != lb, V12[a, b, c, d], np.where(la_ == 0, V11[a, b, c, d]-V11[a, b, d, c], V22[a, b, c, d]-V22[a, b, d, c]))
def pattern(st, Q):
    r, c_, s_, k_ = [], [], [], []
    for k, (a, b, c, d) in enumerate(Q.tolist()):
        j = np.nonzero((st >> c) & (st >> d) & 1)[0]; x = st[j]
        sg = parity(x & ((1 << c)-1)); x = x ^ (1 << c); sg = sg*parity(x & ((1 << d)-1)); x = x ^ (1 << d)
        e = ((x >> a) & 1) + ((x >> b) & 1) == 0; x, j, sg = x[e], j[e], sg[e]
        sg = sg*parity(x & ((1 << b)-1)); x = x | (1 << b); sg = sg*parity(x & ((1 << a)-1)); x = x | (1 << a)
        r.append(np.searchsorted(st, x)); c_.append(j); s_.append(sg); k_.append(np.full(len(j), k))
    return [np.concatenate(z).astype(np.int32) for z in (r, c_, s_, k_)]
def one_body(st, U, off, to=None):
    """sum U[a,c] c+_a c_c on the modes off..off+len(U)-1"""
    to = st if to is None else to; r, c_, v = [], [], []
    for a in range(len(U)):
        for c in range(len(U)):
            if abs(U[a, c]) < 1e-15: continue
            i, k = a+off, c+off; j = np.nonzero((st >> k) & 1)[0]; x = st[j]; sg = parity(x & ((1 << k)-1)); x = x ^ (1 << k)
            e = ((x >> i) & 1) == 0; x, j, sg = x[e], j[e], sg[e]; sg = sg*parity(x & ((1 << i)-1)); x = x | (1 << i)
            p = np.searchsorted(to, x); r.append(p); c_.append(j); v.append(sg*U[a, c])
    return sp.csr_matrix((np.concatenate(v), (np.concatenate(r), np.concatenate(c_))), shape=(len(to), len(st)))
def ham(st, pat, am):
    r, c, s, k = pat; v = s*am[k]
    if np.iscomplexobj(v) and np.abs(v.imag).max() < 1e-13: v = v.real
    return sp.csr_matrix((v, (r, c)), shape=(len(st),)*2)
def low(H, k=2):
    if H.shape[0] <= 1300: w, v = la.eigh(H.toarray(), subset_by_index=[0, min(k, H.shape[0])-1])
    else: w, v = sla.eigsh(H, k=k, which='SA', tol=1e-12, v0=np.ones(H.shape[0])); i = np.argsort(w); w, v = w[i], v[:, i]
    return w, v
def s111(st, D):
    """the part of prod_m (c+_m1 + c+_m2)|0> in the basis st, normalised"""
    full = (1 << D)-1; out = np.zeros(len(st))
    for i, x in enumerate(st.tolist()):
        a, b = x & full, x >> D
        if a ^ b != full: continue
        w = [m if (a >> m) & 1 else D+m for m in range(D)]
        out[i] = (-1)**sum(w[p] > w[q] for p in range(D) for q in range(p+1, D))
    return out/np.linalg.norm(out)
def weyl(D, s, t):
    W = np.zeros((D, D), complex)
    for j in range(D): W[(j+t) % D, j] = np.exp(-1j*np.pi*s*(2*j+t)/D)
    return W
def coul(d=0.0, sign=1.0): return lambda qx, qy: sign*2*np.pi*np.exp(-np.hypot(qx, qy)*d)/np.hypot(qx, qy)
