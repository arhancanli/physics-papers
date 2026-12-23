"""Test B, written separately from test A. Floating point; not part of the proofs.
 B1 The representation (4.4): net charge N, path of chi, sign (-1)^(k.N), half-angle phases, against the basis (n_1,n_2); two sites, same time slicing in both. Two controls.
 B2 z[chi,k] for given random paths of chi on a ring of 4, all charge sectors: real, positive, insensitive to a common twist.
 B3 One rotor per site with frozen random hopping amplitudes |tau_b| <= t (rings of 4 and 6, torus 3x3): ground state energy and common twist against (4.13) and Theorem 2.3(a)."""
import itertools, sys, resource
import numpy as np
from scipy.linalg import expm
from scipy.sparse import lil_matrix, diags
from scipy.sparse.linalg import eigsh
bad = 0
def need(name, cond):
    global bad
    print(("ok      " if cond else "FAILED  ")+name); bad += not cond
Uc, u, J, t1, t2 = 6., 2., .8, .9, .4; eps, M = .2, 5
def original(c=5):
    st = [(a, b, e, -a-b-e) for a in range(-c, c+1) for b in range(-c, c+1) for e in range(-c, c+1) if abs(a+b+e) <= c and abs(a+e) <= 1]; ix = {s: i for i, s in enumerate(st)}; V = np.zeros((len(st),)*2)
    for s, i in ix.items():
        for d, a in (((1, -1, 0, 0), t1), ((0, 0, 1, -1), t2), ((1, -1, -1, 1), J)):
            r = tuple(np.add(s, d))
            if r in ix: V[ix[r], i] -= a/2; V[i, ix[r]] -= a/2
    K = np.array([Uc/2*((a+e)**2+(b+d)**2)+u/8*((a-e)**2+(b-d)**2) for a, b, e, d in st]); h = expm(-eps/2*V)
    return np.trace(np.linalg.matrix_power(h@(np.exp(-eps*K)[:, None]*h), M))
def paths(sign=True, half=True, G=20):          # chi_1, chi_2 on a grid of [0, 2 pi), N = (k, -k), |k| <= 1
    g = 2*np.pi*np.arange(G)/G; ks = (-1, 0, 1); dc = g[:, None]-g[None, :]; n = len(ks); D = n*G*G; K = np.zeros((D, D)); H = np.zeros((D, D), complex)
    for a, k in enumerate(ks):
        ker = sum(np.exp(-(dc-2*np.pi*j)**2/(2*eps*u))*((-1)**(j*k) if sign else 1) for j in range(-4, 5))/np.sqrt(2*np.pi*eps*u)*2*np.pi/G
        K[a*G*G:(a+1)*G*G, a*G*G:(a+1)*G*G] = np.kron(ker, ker)*np.exp(-eps*Uc*k*k)
    for i in range(G):
        for j in range(G):
            d = g[i]-g[j]; c = np.exp((.5j if half else 1j)*d); m = np.diag(np.full(n-1, -(t1*c+t2/c)/2), -1); p = [a*G*G+i*G+j for a in range(n)]
            H[np.ix_(p, p)] = expm(-eps/2*(m+m.conj().T-J*np.cos(d)*np.eye(n)))
    return np.trace(np.linalg.matrix_power(H@K@H, M)).real
a, b, c, d = original(), paths(), paths(sign=False), paths(half=False)
need(f"B1 trace in the basis (n_1,n_2) {a:.7f}, in the representation (4.4) {b:.7f}", abs(a-b) < 1e-5*a)
need(f"   controls: without the sign {c:.4f}, with exp(i chi) for exp(i chi/2) {d:.4f}: both differ, as they must", min(abs(c-a), abs(d-a)) > 1e-3*a)
rng = np.random.default_rng(5); L = 4; N = np.array(list(itertools.product((-1, 0, 1), repeat=L))); ix = {tuple(r): i for i, r in enumerate(N)}; n = len(N); hop = []
for x in range(L):
    m = np.zeros((n, n))
    for i, r in enumerate(N):
        w = r.copy(); w[x] += 1; w[(x+1) % L] -= 1
        if tuple(w) in ix: m[ix[tuple(w)], i] = 1
    hop.append(m)
def z(chi, k, Uc, t1, t2, dt, phi):
    P = np.diag(((-1.)**(N@k)).astype(complex))
    for ch in chi:
        H = np.diag(Uc/2*(N**2).sum(1)).astype(complex)
        for x in range(L):
            d = (ch[x]-ch[(x+1) % L])/2; m = -(t1*np.exp(1j*d)+t2*np.exp(-1j*d))/2*np.exp(-1j*phi/L)*hop[x]; H += m+m.conj().T
        P = expm(-dt*H)@P
    return np.trace(P)
for Uc, t1, t2 in ((12, .5, .5), (12, .9, .1), (40, .5, .5)):
    beta, M = 3., 15; wo = im = 0; mn = 9
    for it in range(5):
        sg = [0, .3, 1.5, 5, 20][it]; chi = np.cumsum(rng.normal(size=(M, L))*sg, 0)+rng.uniform(0, 6, L); k = rng.integers(-1, 2, L) if it else np.zeros(L, int)
        p, q = z(chi, k, Uc, t1, t2, beta/M, np.pi), z(chi, k, Uc, t1, t2, beta/M, 0.); im = max(im, abs(p.imag/p), abs(q.imag/q)); mn = min(mn, p.real, q.real); wo = max(wo, abs(np.log(p.real/q.real)))
    need(f"B2 U_c={Uc} t=({t1},{t2}): imaginary part {im:.0e}, smallest z {mn:.4f} > 0, |ln z(pi)-ln z(0)|/beta {wo/beta:.1e} below the expected order 4L(t/U_c)^4 U_c = {4*L*Uc**-3.:.1e}", im < 1e-9 and mn > 0 and wo/beta <= 4*L*Uc**-3.)
def lat(shape):
    s = list(itertools.product(*[range(n) for n in shape])); ix = {x: i for i, x in enumerate(s)}; b = []
    for x in s:
        for a in range(len(shape)): y = list(x); y[a] = (y[a]+1) % shape[a]; b.append((ix[x], ix[tuple(y)], a))
    return len(s), b
def Gl(shape, q): p = np.array(list(itertools.product(*[2*np.pi*np.arange(n)/n for n in shape]))); return np.mean(1/(1-q*np.cos(p).mean(1)))-1
for shape, c in (((4,), 3), ((6,), 2), ((3, 3), 1)):
    n, b = lat(shape); d = len(shape); C = [x for x in itertools.product(range(-c, c+1), repeat=n) if sum(x) == 0]; ix = {x: i for i, x in enumerate(C)}; hp = []; L = shape[0]
    for x, y, a in b:
        m = lil_matrix((len(C),)*2)
        for s, i in ix.items():
            r = list(s); r[x] += 1; r[y] -= 1; r = tuple(r)
            if r in ix: m[ix[r], i] = 1
        hp.append(m.tocsr())
    dg = np.array([sum(v*v for v in s)/2 for s in C], float); qs = np.linspace(.05, .95, 600); f = np.array([q*np.exp(-Gl(shape, q))/(1+Gl(shape, q)/2) for q in qs]); im = int(np.argmax(f)); kap = f[im]
    for frac in (.25, .6, .99):
        t = frac*kap/(4*d); g = Gl(shape, qs[np.argmax(f[:im+1] >= 4*d*t)]); al = .5/(1+g/2)*g/2; r1 = r2 = 0
        for it in range(4):
            tb = [.5*t+.5*t*np.exp(1j*rng.uniform(-3, 3)) if it else t for _ in b]
            def E(phi):
                H = sum(hp[k]*(-tb[k]/2*np.exp(-1j*phi/L*(a == 0))) for k, (x, y, a) in enumerate(b)); return eigsh(H+H.getH()+diags(dg), k=1, which='SA', return_eigenvectors=False)[0]
            e0 = E(0.); r1 = max(r1, -e0/(n*al)); r2 = max(r2, abs(E(np.pi)-e0)/(Gl(shape, qs[im])/2*n*frac**L))
        need(f"B3 {shape}, {frac} of the threshold: -E_0 is {r1:.3f} of the bound; |E(pi)-E(0)| is {r2:.2e} of the bound", r1 <= 1 and r2 <= 1)
        if frac == .25: keep = r2
        if frac == .99: need("   the ratio is constant in t within 20 per cent: the power (t/U_c)^L is the right one", abs(r2/keep-1) < .2)
print("memory", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6), "MB"); print("RESULT ok" if bad == 0 else "RESULT failed"); sys.exit(bad != 0)
