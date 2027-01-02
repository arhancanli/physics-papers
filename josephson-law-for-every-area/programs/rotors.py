# Arrays of rotors whose phase is held only at the far faces (or by a flux through a ring). Floating point.
# 1. classical strips of every length by transfer matrices; 2. quantum rotors at T = 0; 3. signs of all jumps and the bound of the lemma on jumps;
# 4. thickness: the cosine law at fixed lam is lost when lam times the thickness is large; controls: false versions that must fail.
import numpy as np, resource, sys
from scipy.sparse import identity, diags, kron as sk, csr_matrix
from scipy.sparse.linalg import eigsh
bad = []; con = []; LAM = (.3, .1, .03, .01); PHI = np.arange(0, 9)*np.pi/8
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1048576. if sys.platform == "darwin" else 1024.)
    if m > 280: sys.exit("STOP: memory %.0f MB" % m)
    return m
# 1. one column of the strip has the angles a (contact layer of bank A), b (contact layer of bank B), and for the ring also a middle layer c
def strip(M, V, along, D, Ls):
    """V(angles): energy of one column without contact; along: couplings along the strip; returns f_L(k) for all L, and <cos D>"""
    n = len(along); g = np.meshgrid(*([np.arange(M)*2*np.pi/M]*n), indexing="ij"); g = [x.ravel() for x in g]; v = V(*g); d = D(*g)
    K = sum(J*(np.cos(x)[:, None]*np.cos(x)+np.sin(x)[:, None]*np.sin(x)) for J, x in zip(along, g)); K = np.exp(K-K.max())
    def spec(k1, k2, vec=False):
        w = np.exp((-v+k1*np.cos(d)+k2*np.sin(d))/2); T = w[:, None]*K*w; s, u = np.linalg.eigh(T) if vec else (np.linalg.eigvalsh(T), None); top = s[-1]; r = s/top
        f = {L: -np.log(top)-(np.log((r**L).sum())/L if L else 0) for L in Ls}
        if not vec: return f
        q = (u*u*np.cos(d)[:, None]).sum(0); return f, {L: ((r**L*q).sum()/(r**L).sum() if L else q[-1]) for L in Ls}
    return spec
def table(name, spec, Ls):
    f0, c = spec(0, 0, True); r = []
    for lam in LAM:
        m = 0
        for p in PHI:
            f = spec(lam*np.cos(p), lam*np.sin(p)); m = max(m, max(abs(f[L]-f0[L]+lam*c[L]*np.cos(p))/(lam*max(abs(c[L]), 1e-3)) for L in Ls))
        r.append(m)
    print("1. %s: amplitude %.4f (L = infinity); largest relative error over all L and phases at lam = .3 .1 .03 .01: %s" % (name, c[0], " ".join("%.3f" % x for x in r))); return r, c
Ls = (2, 4, 8, 32, 128, 1024, 0)                      # 0 stands for L = infinity
a = lambda A, B: (lambda x, y: -A*np.cos(x)-B*np.cos(y))
S = strip(18, a(.9, .4), (1.2, .6), lambda x, y: x-y, Ls); r, c = table("junction, two unequal banks", S, Ls)
def single(h, J, M=64):
    x = np.arange(M)*2*np.pi/M; w = np.exp(h*np.cos(x)/2); s, u = np.linalg.eigh(w[:, None]*np.exp(J*np.cos(x[:, None]-x))*w); return (u[:, -1]**2*np.cos(x)).sum()
mm = single(.9, 1.2)*single(.4, .6); print("   product of the two surface amplitudes: %.4f" % mm)
if r[-1] > .03 or r[0] < 3*r[2] or abs(mm-c[0]) > 1e-6: bad.append("junction")
S = strip(10, lambda x, y, z: -.8*np.cos(x-z)-1.3*np.cos(z-y), (.7, .5, .9), lambda x, y, z: x-y, (2, 8, 64, 0)); r, c = table("ring, three unequal layers", S, (2, 8, 64, 0))
if r[-1] > .03 or r[0] < 3*r[2]: bad.append("ring")
S = strip(18, lambda x, y: -2*np.cos(2*x)-2*np.cos(2*y), (3., 3.), lambda x, y: x-y, Ls); f0, c = S(0, 0, True); q = [max(abs(S(l, 0)[L]-f0[L])/l for L in Ls) for l in LAM]
print("   CONTROL bonds to the far side carry only cos 2 theta: amplitude %.1e, energy/lam stays at %s" % (abs(c[0]), " ".join("%.2f" % x for x in q))); con.append(min(q) > .2)
# 2. quantum rotors, T = 0: two columns of two islands, different charging energies, bonds along the strip, to the far faces, contact
m = 3; N = 2*m+1; n1 = diags(np.arange(-m, m+1).astype(float)); up = csr_matrix(np.diag(np.ones(N-1), -1)); I = identity(N, format="csr")
def at(o, i, k):
    r = identity(1, format="csr")
    for j in range(k): r = sk(r, o if j == i else I, format="csr")
    return r
E = [at(up, i, 4) for i in range(4)]; Q = [at(n1@n1, i, 4) for i in range(4)]; co = lambda X: (X+X.T)/2       # islands a0 a1 b0 b1
H0 = .5*(Q[0]+Q[1])+.8*(Q[2]+Q[3])-1.*co(E[0]@E[1].T)-.7*co(E[2]@E[3].T)-.6*(co(E[0])+co(E[1]))-.9*(co(E[2])+co(E[3])); C = E[0]@E[2].T+E[1]@E[3].T
e0, v = eigsh(H0, k=1, which="SA"); v = v[:, 0]; c = v@(C@v)/2; ca = v@(E[0]@v); cb = v@(E[2]@v); r = []
for lam in LAM:
    r.append(max(abs(eigsh((H0-lam*(np.exp(-1j*p)*C+np.exp(1j*p)*C.T)/2).tocsc(), k=1, which="SA", return_eigenvectors=False)[0]-e0[0]+2*lam*c*np.cos(p))/(2*lam*c) for p in PHI[::2]))
print("2. quantum rotors, T = 0: amplitude %.5f = product %.5f; relative error %s" % (c, ca*cb, " ".join("%.3f" % x for x in r)))
if abs(c-ca*cb) > 1e-8 or r[-1] > .03 or r[0] < 3*r[2]: bad.append("quantum")
# 3. jumps: system 1 with contact +kap, system 2 with contact -kap' ; d(cos D) = <cos D>_1 - <cos D>_2 for all integer combinations D
k3 = lambda a, b, c: np.kron(np.kron(a, b), c)
m3 = 4; N3 = 2*m3+1; n3 = np.diag(np.arange(-m3, m3+1.)); u3 = np.diag(np.ones(N3-1), -1); I3 = np.eye(N3)
def shift(p): return np.linalg.matrix_power(u3 if p >= 0 else u3.T, abs(p))
def system(U, J, k, T, neg=False):     # three islands: a - g, a - c, c - g, c - b ; contact a - b
    e = [k3(u3, I3, I3), k3(I3, u3, I3), k3(I3, I3, u3)]; q = [k3(n3@n3, I3, I3), k3(I3, n3@n3, I3), k3(I3, I3, n3@n3)]; s = lambda X: (X+X.T)/2
    H = sum(u*x for u, x in zip(U, q))-J[0]*s(e[0])-J[1]*s(e[0]@e[1].T)-J[2]*s(e[1])-J[3]*s(e[1]@e[2].T)*(-1 if neg else 1)-k*s(e[0]@e[2].T)
    w, v = np.linalg.eigh(H); p = np.exp(-(w-w[0])/T) if T else (w-w[0] < 1e-10)*1.; return (v*(p/p.sum()))@v.T
rng = np.random.default_rng(3); lo = 9; worst = 0; neg = 0; D = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -1, 0), (0, 1, -1), (1, 0, -1), (1, 1, 0), (1, 1, -1), (1, -2, 1), (2, 0, -1)]
O = {d: tuple(a.astype("int32") for a in np.nonzero(k3(shift(d[0]), shift(d[1]), shift(d[2])))) for d in D}; val = lambda rho, d: rho[O[d]].sum()
K = np.arange(1, 60)
def tau(y): t = y**(np.arange(0, 90)+1.)/np.cumprod(np.r_[1., np.arange(1, 90)]); return np.exp(y)*np.array([t[k:].sum() for k in K])
for i in range(16):      # charges -4..4; with a cut at 2 spurious negative jumps of size 1e-3 appear
    U = rng.uniform(.2, 2, 3); J = rng.uniform(.1, 3, 4); ka = 10**rng.uniform(-4, 0); kb = ka*rng.uniform(0, 1); T = [0, rng.uniform(.1, 1)][i % 2]; A, B = system(U, J, ka, T), system(U, J, -kb, T)
    d = {x: val(A, x)-val(B, x) for x in D}; lo = min(lo, min(d.values()))
    for w in 10**np.linspace(-4, 0, 30):
        if T and w > 1/T: continue
        y = 2*J[3]*w; bd = 2*(((4/y)*(K*d[(1, -1, 0)]/2+tau(y))).min()+d[(1, -1, 0)]+d[(0, 1, -1)]+w*np.sqrt((U[0]+U[1])*(U[1]+U[2]))); worst = max(worst, d[(1, 0, -1)]/bd)
    A, B = system(U, J, ka, T, True), system(U, J, -kb, T, True); neg = min(neg, min(val(A, x)-val(B, x) for x in D))
print("3. jumps of 10 correlations in 16 pairs of systems: smallest %.1e (must be >= 0 up to rounding); jump of the path / bound of the lemma at most %.3f" % (lo, worst))
if lo < -1e-10 or worst > 1: bad.append("jumps")
print("   CONTROL one bond with the wrong sign: smallest jump %.3f" % neg); con.append(neg < -1e-3)
# 4. thickness: classical, T = 0: n vertical bonds of strength 1 in series with the contact lam
o = []
for lR in (.01, .1, 1, 10):
    n = 50; lam = lR/n; x = np.linspace(0, np.pi, 20001); en = [lam*(1-np.cos(p-x[x <= p+1e-12]))+n*(1-np.cos(x[x <= p+1e-12]/n)) for p in PHI]; e = np.array([q.min() for q in en]); o.append(np.abs(e/lam-(1-np.cos(PHI))).max()/2)
print("4. fifty layers, relative error of the cosine law at lam x thickness = .01 .1 1 10: %s" % " ".join("%.3f" % x for x in o)); con.append(o[-1] > .3)
if o[0] > .02: bad.append("thickness")
print("controls that fail as they must: %d of %d; peak memory %.0f MB" % (sum(con), len(con), peak()))
print("RESULT: all passed" if not bad and all(con) else "RESULT: FAILED %s" % bad)
