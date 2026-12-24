# Program 2, separately written; ball arithmetic (python-flint) at ONE value of U, every even L >= 2U+20.
# Differences from program 1: other enumeration of the clusters (second.cpp), integrals over w = (U/2) v/(1-v) by adaptive complex enclosures (acb.integral), numbers of negative
# eigenvalues by congruence and Gershgorin discs, other trial numbers for c(U), no intervals in U and no monotonicity.
# usage: second.py BINDIR GFILE U d p q     (U decimal; d = wanted surplus; the two holes share a patch of p x q removed particles)      last line: RESULT second ...
import sys, os, math, time, subprocess, tempfile
import numpy as np
from flint import arb, acb, arb_mat, acb_mat, ctx, fmpq
ctx.prec = 80
BIN, GF = sys.argv[1:3]; UQ = fmpq(int(round(float(sys.argv[3])*1000)), 1000); d0 = float(sys.argv[4]); p, q = int(sys.argv[5]), int(sys.argv[6]); t0 = time.time()
TMP = tempfile.mkdtemp(prefix='second_', dir=os.environ.get('OUT') or None)
Uf = float(UQ.p)/float(UQ.q); U = arb(UQ); U2 = U*U; q4 = U2/4; L0 = 26 if Uf >= 12 else 34      # torus of the Fourier sums; every torus of the theorem has L >= 34
N4 = ((1, 0), (-1, 0), (0, 1), (0, -1))
def star(cells): return sorted({(x+i, y+j) for x, y in cells for i, j in N4+((0, 0),)})

# ---- floating point: proposals only ----
def patch_levels(cells):
    A = np.zeros((L0*L0, L0*L0)); ix = lambda x, y: (x % L0)*L0+y % L0
    for x in range(L0):
        for y in range(L0):
            for k in (ix(x+1, y), ix(x, y+1)): A[ix(x, y), k] = A[k, ix(x, y)] = 1
    s = np.array([1. if (x+y) % 2 else -1. for x in range(L0) for y in range(L0)])
    for x, y in cells: s[ix(x+10, y+11)] = -1
    w = np.linalg.eigvalsh(np.diag(Uf/2*s)-A); n = int((s < 0).sum()); return -w[n-1], -w[n-2]
OM = np.array([4, 5, 6, 22/3, 9]); KA = np.array([1, 3, 3, 5, 7.]); gx, gw = np.polynomial.legendre.leggauss(200); gv = (gx+1)/2; gw = gw/2; w_ = Uf/2*gv/(1-gv); m_ = w_*w_+Uf*Uf/4; jw = gw*w_*w_/math.pi*Uf/2/(1-gv)**2
def c_float():
    def F(p):
        p = np.abs(p)/np.abs(p).sum(); o, k = p@OM, p@KA; z = 1/(m_+o)/((m_+o)-Uf*Uf*k/(m_+16))
        return min((jw*(2*z*Uf*Uf*(2/(m_+o)-(m_+OM[d])/(m_+o)**2)-z*z*(Uf*Uf*(m_+OM[d])-Uf**4*KA[d]/(m_+16)))).sum() for d in range(5)), o, k
    rng = np.random.default_rng(1); b = np.array([.4, .1, .3, .1, .1]); v = F(b)[0]; h = .5
    for i in range(3000):
        y = np.abs(b*np.exp(h*rng.normal(size=5))); f = F(y)[0]
        if f > v: b, v = y/y.sum(), f
        elif i % 60 == 59: h = max(h*.8, .01)
    return 2*v, F(b)[1], F(b)[2]
def blocks(C):
    S = set(C); H = sorted({(x+i, y+j) for x, y in C for i, j in N4}-S); R = sorted({(x+i, y+j) for x, y in H for i, j in N4}-S-set(H)); adj = lambda P, Q: np.array([[int(abs(a[0]-b[0])+abs(a[1]-b[1]) == 1) for b in Q] for a in P])
    return len(C), len(H), adj(C, C), adj(C, H), adj(R, H)
def theta_float(C, r, a):
    n, h, A, B, Br = blocks(C); BB = Br.T@Br; I = np.eye(h); lo, hi = r+1e-6, np.linalg.eigvalsh(A*1.)[-1]
    for _ in range(50):
        m = (lo+hi)/2; k = 1/(Uf+a-m)
        if np.linalg.eigvalsh(A-k*B@np.linalg.solve(I+k/(m-r)*BB, B.T))[-1] <= m: hi = m
        else: lo = m
    return hi

# ---- kernels, integrals and signatures: balls ----
cs = [(2*arb.pi()*a/L0).cos() for a in range(L0)]; ks = [(a, b) for a in range(L0//2+1) for b in range(a+1)]; mult = {}
for a in range(L0):
    for b in range(L0): x, y = min(a, L0-a), min(b, L0-b); k = (max(x, y), min(x, y)); mult[k] = mult.get(k, 0)+1
E2 = [(lambda z: z*z)(2*cs[a]+2*cs[b]) for a, b in ks]
KAP = math.asinh(math.sqrt(Uf*Uf/4*.6)/2); SH = float(4*math.sinh(KAP)**2)
def dist(C):
    ds = {}; T = [[None]*len(C) for _ in C]
    for i, a in enumerate(C):
        for j, b in enumerate(C): x, y = abs(a[0]-b[0]), abs(a[1]-b[1]); d = (max(x, y), min(x, y)); T[i][j] = ds.setdefault(d, len(ds))
    M = arb_mat(len(ds), len(ks), [(cs[d[0]*a % L0]*cs[d[1]*b % L0]+cs[d[0]*b % L0]*cs[d[1]*a % L0])/2*mult[(a, b)]/(L0*L0) for d in ds for a, b in ks])
    A = [[int(abs(a[0]-b[0])+abs(a[1]-b[1]) == 1) for b in C] for a in C]; A2v = [sum((M[i, j]*E2[j] for j in range(len(ks))), arb(0)) for i in range(len(ds))]; return T, M, A, A2v, max(d[0] for d in ds)
def images(far, kap): return 72*math.exp(-kap*(L0-far))          # all images of the tori L0 and L >= 34: 2 * sum_k 8k exp(-kap (L0 k - far)), rounded up
def integral(C, patch):
    """patch: Delta of the chessboard with the light patch C; otherwise the lower bound D(C) for a cluster"""
    n = len(C); T, Mr, Ai, A2v, far = dist(C); M = acb_mat(Mr); A = acb_mat(arb_mat(Ai)); im = images(far, KAP); A2 = acb_mat(n, n, [acb(A2v[T[i][j]]) for i in range(n) for j in range(n)]); I = acb_mat(n, n, [int(i == j) for i in range(n) for j in range(n)])
    def f(v, an):
        s = 1-v; s2 = s*s; mu = q4*(v*v+s2); den = [1/(mu+s2*e) for e in E2]; bad = acb(arb('nan'))
        # lower bound of |mu + s2 z^2| for z = eps(k + i kappa) = a + ib, |b| <= 2 sinh kappa, |z| <= 2 cosh kappa + 2 (also for smaller kappa: no pole is crossed)
        low = mu.real-abs(s2)*(2*math.cosh(KAP)+2.000001)**2
        if s2.real > 0:
            l2 = mu.real-abs(s2)*abs(s2)/s2.real*(SH+1e-9)
            if not low > 0 or float(l2.lower()) > float(low.lower()): low = l2
        if not low > 0: return bad
        e1 = arb(0, float((im/low).upper())); e2 = arb(0, float((im/low/low).upper())); g = M*acb_mat(len(ks), 1, den); g2 = M*acb_mat(len(ks), 1, [x*x for x in den]); eb, eb2 = acb(e1, e1), acb(e2, e2)
        R1 = acb_mat(n, n, [g[T[i][j], 0]+eb for i in range(n) for j in range(n)]); R2 = acb_mat(n, n, [g2[T[i][j], 0]+eb2 for i in range(n) for j in range(n)]); s4 = s2*s2; W = A*R2*A
        try: Z = (R1.inv()-A*R1*A*(U2*s4)).solve(W) if patch else (I*mu+A2*s2-A*R1*A*(U2*s4)).solve(W)
        except ZeroDivisionError: return bad
        return sum((Z[i, i] for i in range(n)), acb(0))*v*v*s2*(U2*U*U2/8)
    return (acb.integral(f, 0, 1, rel_tol=arb(2)**-34, abs_tol=arb(2)**-34)/arb.pi()).real
def c_ball():
    c0, o, k = c_float(); o, k = fmpq(int(o*10**6), 10**6), fmpq(int(k*10**6), 10**6); r = []
    for om, kd in ((4, 1), (5, 3), (6, 3), (fmpq(22, 3), 5), (9, 7)):
        def f(v, an, om=om, kd=kd):
            s2 = (1-v)*(1-v); mu = q4*(v*v+s2); a = mu+s2*o; z = 1/a/(a-U2*k*s2*s2/(mu+16*s2))
            return v*v*(U2*U*U2/8)/arb.pi()*(2*z*(2/a-(mu+om*s2)/a/a)*s2-z*z*((mu+om*s2)-U2*kd*s2*s2/(mu+16*s2))*s2)
        r.append(acb.integral(f, 0, 1, rel_tol=arb(2)**-40, abs_tol=arb(2)**-40).real)
    return 2*min(r, key=lambda x: float(x.lower())), c0
def negative(M):
    """number of negative eigenvalues: congruence with floating eigenvectors, then discs (dominance also proves that the congruence is invertible); None if undecided"""
    n = M.nrows(); F = np.array([[float(M[i, j].mid()) for j in range(n)] for i in range(n)]); V = arb_mat(np.linalg.eigh((F+F.T)/2)[1].tolist()); D = V.transpose()*M*V; neg = 0
    for i in range(n):
        r = sum((abs(D[i, j]) for j in range(n) if j != i), arb(0))
        if D[i, i] > r: continue
        if D[i, i] < -r: neg += 1
        else: return None
    return neg
def level_count(C, lam):
    """number of levels of the patch in (-lam, 0)"""
    T, M, A, _, far = dist(C); n = len(C); base = q4-arb(lam)*arb(lam); kl = math.asinh(math.sqrt(float(base.lower())*.6)/2); low = base-float(4*math.sinh(kl)**2)-1e-9; assert low > 0 and arb(lam) < U/2
    e = arb(0, float((images(far, kl)/low).upper())); g = M*arb_mat(len(ks), 1, [1/(base+x) for x in E2]); R = arb_mat(n, n, [g[T[i][j], 0]+e for i in range(n) for j in range(n)]).inv(); return negative(arb_mat(n, n, [R[i, j]+U*A[i][j] for i in range(n) for j in range(n)]))
def classes(f):
    cl = {}
    for l in open(f):
        a = l.split(); C = [(int(a[i]), int(a[i+1])) for i in range(5, len(a), 2)]; im = []
        for sx in (1, -1):
            for sy in (1, -1):
                for sw in (1, -1): R = [(sx*x, sy*y)[::sw] for x, y in C]; mx = min(z[0] for z in R); my = min(z[1] for z in R); im.append(tuple(sorted((z[0]-mx, z[1]-my) for z in R)))
        cl[min(im)] = (int(a[0]), int(a[1]), int(a[2]), int(a[3]), float(a[4]))
    return cl

# ---- two holes: upper bound ----
P = star([(i+j, i-j) for i in range(p) for j in range(q)]); la, lb = [fmpq(math.ceil(x*1e9+5000), 10**9) for x in patch_levels([(i+j, i-j) for i in range(p) for j in range(q)])]
na, nb = level_count(P, la), level_count(P, lb); assert na is not None and nb is not None and na >= 1 and nb >= 2
DP = integral(P, True); e2 = DP+arb(la)+arb(lb); tau = float((U/2-e2/2).lower())-1e-12; print(f'U={sys.argv[3]} patch {p}x{q}: Delta {DP.str(12)} E2-E0-U <= {float((e2-U).upper()):.9f}; tau >= {tau:.9f}  [{time.time()-t0:.1f} s]', flush=True)
cb, c0 = c_ball(); c = float(cb.lower())-1e-12; print(f'c(U) {cb.str(12)}  [{time.time()-t0:.1f} s]', flush=True)
# ---- one hole: lower bound ----
G = [0.]+[float(l.split()[1])+1e-7 for l in open(GF) if l[0].isdigit()]; tq = tau-d0; assert all(g < 4 for g in G[:41]); lst = TMP+'/list.txt'
out = subprocess.run([BIN+'/second', 'C', repr(c-1e-9), repr(tq-1e-6), GF, lst], capture_output=True, text=True).stdout; assert 'RESULT C done' in out, out; cl = classes(lst); print(out.split('\n')[0], 'classes', len(cl), flush=True)
rest = [e for e in range(41, 400) if tq+c*e < 4]; tail = True
if rest:
    h = TMP+'/tail.txt'; open(h, 'w').write(''.join(f'{e} {tq+c*e-1e-7:.10f}\n' for e in rest)); r = subprocess.run([BIN+'/second', 'H', h], capture_output=True, text=True); tail = r.returncode == 0 and 'violations 0' in r.stdout; print(f'bond numbers {rest[0]} to {rest[-1]}:', r.stdout.strip().split('\n')[-1], flush=True); os.remove(h)
os.remove(lst); os.rmdir(TMP); worst = 9; G += [4.]*400
for C, (e, f, o, closed, lam) in sorted(cl.items(), key=lambda z: z[1]):
    D = float(integral(list(C), False).lower())
    for j in range(o, 200):
        m = e+f+j
        if m % 2 or (closed and j == 2): continue
        if lam+1e-9 <= tq+c*m: break
        th = theta_float(C, G[j], G[f+j])+1e-8; nn, h, A, B, Br = blocks(C); r = arb(G[j]); k = 1/(U+arb(G[f+j])-arb(th)); assert arb(th) > r
        N = arb_mat(h, h, [int(i == l) for i in range(h) for l in range(h)])+arb_mat((Br.T@Br).tolist())*(k/(arb(th)-r)); Bm = arb_mat(B.tolist()); Q = arb_mat(nn, nn, [int(i == l) for i in range(nn) for l in range(nn)])*arb(th)-arb_mat(A.tolist())+(Bm*N.solve(Bm.transpose()))*k
        assert negative(Q) == 0; low = max(D, c*m)+tau-th-1e-12; worst = min(worst, low); print(f'  {nn} sites, e={e} f={f} j={j}: D(C) >= {D:.9f} theta <= {th:.7f} surplus >= {low:.6f}  [{time.time()-t0:.1f} s]', flush=True)
ok = worst >= d0 and tail
print(f"RESULT second U={sys.argv[3]}: 2E1-E2-E0 >= {2*d0:g} {'CERTIFIED for every even L >= 2U+20' if ok else 'NOT certified'}; smallest surplus of a listed cluster {worst:.6f}; {time.time()-t0:.0f} s"); sys.exit(0 if ok else 1)
