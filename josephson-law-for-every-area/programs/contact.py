# Two banks of electrons (attractive Hubbard + pair hopping) or of hard-core pairs, joined by pair hopping, by exact diagonalisation (floating point).
# 1. zeros of the partition function of one bank; 2. one bank in static fields of any direction; 3. the law for two banks;
# 4. many contact bonds; 5. second harmonic; 6. search for the worst case; controls: false versions that must fail.
import numpy as np, resource, sys
rng = np.random.default_rng(20270102); bad = []; con = []
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1048576. if sys.platform == "darwin" else 1024.)
    if m > 280: sys.exit("STOP: memory %.0f MB" % m)
    return m
def kron(*a):
    r = np.eye(1)
    for x in a: r = np.kron(r, x)
    return r
def fermions(n):      # modes 0..2n-1, mode 2x = site x up, 2x+1 = site x down
    a = np.array([[0, 1.], [0, 0]]); z = np.diag([1., -1.]); N = 2*n
    return [kron(*([z]*j + [a] + [np.eye(2)]*(N-j-1))) for j in range(N)]
CACHE = {}
def electrons(n):
    if n not in CACHE:
        c = fermions(n); CACHE[n] = (c, [c[2*x+1]@c[2*x] for x in range(n)])
    return CACHE[n]
def s12(b): return (b+b.T)/2, (b.T-b)/2j
def herm(n, s): a = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)); return s*(a+a.conj().T)/2
def electron_bank(n, nc, h, kind="ok"):
    """contact sites 0..nc-1 with pin >= h; the other sites have pin 0 or a random one"""
    c, b = electrons(n); d = 4**n; A = herm(n, rng.choice([.1, 1, 4])); A[np.diag_indices(n)] = rng.normal(size=n)*rng.choice([0, 1, 4])
    Ad = A.conj(); U = rng.exponential(1, n)*rng.choice([0, 1, 6]); J = np.abs(herm(n, rng.choice([0, .5, 3])))*(1-np.eye(n)); zee = np.zeros(n)
    if kind != "ok": A = herm(n, .3*h if kind != "repulsive" else .03*h); A[np.diag_indices(n)] = 0; Ad = A.conj(); U = U*0; J = J*0      # false versions: all energies of the order of h
    if kind == "repulsive": U = -h*rng.uniform(.6, 1.8, n); A[np.diag_indices(n)] = -U/2+h*rng.normal(size=n)*.1; Ad = A.conj()
    if kind == "spin field": zee = h*rng.uniform(.2, .8, n)
    if kind == "pair hopping of the wrong sign": J = -h*rng.uniform(.5, 2)*(1-np.eye(n))
    if kind == "hopping not time-reversal invariant": Ad = A-np.diag(h*rng.uniform(-.6, .6, n))+.1j*h*rng.normal()*(np.eye(n, k=1)-np.eye(n, k=-1))
    H = np.zeros((d, d), complex)
    for x in range(n):
        H -= U[x]*c[2*x].T@c[2*x]@c[2*x+1].T@c[2*x+1]+zee[x]*(c[2*x].T@c[2*x]-c[2*x+1].T@c[2*x+1])
        for y in range(n):
            H -= A[x, y]*c[2*x].T@c[2*y]+Ad[x, y]*c[2*x+1].T@c[2*y+1]
            if x != y: H -= J[x, y]*b[x].T@b[y]
    pin = np.where(np.arange(n) < nc, h*rng.choice([1, 1, 1.5], n), h*rng.choice([0, 0, 1], n))
    for x in range(n): H -= pin[x]*s12(b[x])[0]
    return H, b
def pair_bank(n, nc, h, kind="ok"):
    """spins 1/2: -J(S1S1+S2S2+r S3S3) with -1 <= r <= 1, potentials, pin"""
    lo = np.array([[0, 1.], [0, 0]]); b = [kron(*([np.eye(2)]*x+[lo]+[np.eye(2)]*(n-x-1))) for x in range(n)]; H = np.zeros((2**n, 2**n), complex)
    for x in range(n):
        s1, s2 = s12(b[x]); H -= h*(rng.choice([1, 1, 1.5]) if x < nc else rng.choice([0, 1]))*s1+rng.normal()*rng.choice([0, 1, 4])*(b[x].T@b[x]-np.eye(2**n)/2)
        for y in range(x):
            t1, t2 = s12(b[y]); J = rng.exponential()*rng.choice([.3, 2]); r = rng.choice([-1, 0, 1, rng.uniform(-1, 1)])
            if kind == "S3S3 too strong": r = rng.choice([-1, 1])*rng.uniform(2, 5); J = h*rng.uniform(.5, 2)
            H -= J*(s1@t1+(s2@t2).real+r*(b[x].T@b[x]-np.eye(2**n)/2)@(b[y].T@b[y]-np.eye(2**n)/2))
    return H, b
def F(H, T):
    w = np.linalg.eigvalsh(H); return w[0] if T == 0 else w[0]-T*np.log(np.exp(-(w-w[0])/T).sum())
def mean(H, T, ops):
    w, v = np.linalg.eigh(H); p = (w-w[0] < 1e-9).astype(float) if T == 0 else np.exp(-(w-w[0])/T); p /= p.sum()
    return np.array([(p*np.einsum("ai,ab,bi->i", v.conj(), o, v).real).sum() for o in ops])
def zeros(H, V, r, beta, m=720):      # number of zeros of Tr exp(-beta(H - zV)) in |z| < r, by the change of the argument
    a = []
    for t in np.arange(m)*2*np.pi/m:
        w = np.linalg.eigvals(H-r*np.exp(1j*t)*V); a.append(np.angle(np.exp(-beta*(w-w.real.min())).sum()))
    return int(round(np.angle(np.exp(1j*np.diff(a+a[:1]))).sum()/2/np.pi))
def law(HA, bA, HB, bB, l, f, T):     # F(A)+F(B)-2 sum l m m' cos f - F(junction), and m, m'
    N = len(l); ma = mean(HA, T, [s12(bA[x])[0] for x in range(N)]); mb = mean(HB, T, [s12(bB[x])[0] for x in range(N)])
    H = np.kron(HA, np.eye(len(HB)))+np.kron(np.eye(len(HA)), HB)
    for x in range(N):
        X = l[x]*np.exp(1j*f[x])*np.kron(bA[x].T, bB[x]); H = H-X-X.conj().T
    s = 2*(l*ma*mb*np.cos(f)).sum(); FA, FB, FF = F(HA, T), F(HB, T), F(H, T)
    return FA+FB-s-FF, ma, mb, s, 1e-10*(1+abs(FF))
def e_bound(l, h): lam = l.max(); return 5.1*lam*l.sum()/(h*(1-2*lam/h))

# 1. zeros
def zero_test(kind, k, pairs=False):
    hit = 0
    for _ in range(k):
        n = 2 if not pairs else rng.integers(2, 4); h = 10**rng.uniform(-1, .5); H, b = (pair_bank if pairs else electron_bank)(n, n, h, kind)
        V = sum(rng.uniform(-1, 1)*(np.cos(t)*s12(b[x])[0]+np.sin(t)*s12(b[x])[1]) for x, t in enumerate(rng.uniform(0, 2*np.pi, n)))
        if kind != "ok": V = sum(s12(x)[0] for x in b)      # false versions: a field along the pin already has zeros
        hit += zeros(H, V, .97*h, (rng.choice([1, 5, 20]) if kind == "ok" else 20)/h) != 0
    return hit
z = zero_test("ok", 20)+zero_test("ok", 20, True); print("1. banks with a zero in |z| < .97 h (40 allowed banks, fields of any direction and sign):", z)
if z: bad.append("zeros")
for k, p in (("repulsive", False), ("spin field", False), ("pair hopping of the wrong sign", False), ("hopping not time-reversal invariant", False), ("S3S3 too strong", True)):
    q = zero_test(k, 40, p); print("   CONTROL %s: %d of 40 banks have zeros" % (k, q)); con.append(q > 0)
# 2. one bank in static fields
w = [0, 9]
for i in range(240):
    n = rng.integers(1, 4); h = 10**rng.uniform(-2, 1); T = [0, 10**rng.uniform(-2.5, .5)][i % 2]
    H, b = (electron_bank if i % 3 else pair_bank)(n, n, h); s = h*rng.uniform(.01, .99); sx = s*rng.choice([-1, 1, .5], n); t = rng.uniform(0, 2*np.pi, n); s = np.abs(sx).max()
    O = [np.cos(t[x])*s12(b[x])[0]+np.sin(t[x])*s12(b[x])[1] for x in range(n)]; g = F(H, T)-F(H-sum(a*o for a, o in zip(sx, O)), T)-(sx*mean(H, T, O)).sum()
    q = g/(.85*s*np.abs(sx).sum()/(h*(1-s/h))); w = [max(w[0], q), min(w[1], q)]
print("2. one bank, 240 cases: second-order part / bound between %.1e and %.3f" % (w[1], w[0]))
if w[0] > 1 or w[1] < -1e-6: bad.append("one bank")
# 3. two banks
def junction(na, nb, N, kind="ok", pairs=(False, False), T=None, hh=None, x=None):
    h = hh or 10**rng.uniform(-2, 1); T = rng.choice([0, 10**rng.uniform(-2.5, .5)]) if T is None else T; lam = h*(x or rng.uniform(.01, .45))
    A = (pair_bank if pairs[0] else electron_bank)(na, N, h, kind); B = (pair_bank if pairs[1] else electron_bank)(nb, N, h)
    l = lam*rng.choice([1, 1, .3], N); f = rng.uniform(0, 2*np.pi, N)*rng.choice([1, 1, 0]); D, ma, mb, s, tol = law(*A, *B, l, f, T); e = e_bound(l, h)
    return D/e, D, tol, e, s
r = []
for size, k in (((1, 1, 1), 60), ((2, 1, 1), 60), ((2, 2, 2), 50), ((3, 1, 1), 15), ((3, 2, 2), 6)):
    for i in range(k): r.append(junction(*size, pairs=((False, False), (False, True), (True, True))[i % 3]))
def crossing(kind):      # T = 0: a bank with two sites whose uniform pin p stands just below the value where its mean pair field jumps
    H, b = electron_bank(2, 2, 1., kind); S = s12(b[0])[0]+s12(b[1])[0]; c = electrons(2)[0]; H = H+sum(s12(x)[0]*a for x, a in zip(b, [np.trace(-H@s12(x)[0]).real/np.trace(s12(x)[0]@s12(x)[0]).real for x in b]))
    def m(p): w, v = np.linalg.eigh(H-p*S); return (v[:, 0].conj()@S@v[:, 0]).real
    P = np.linspace(.05, 4, 80); y = np.array([m(p) for p in P]); j = np.argmax(np.diff(y)); a, z = P[j], P[j+1]
    if y[j+1]-y[j] < .15: return 0.
    for _ in range(40):
        q = (a+z)/2; a, z = (q, z) if abs(m(q)-y[j]) < abs(m(q)-y[j+1]) else (a, q)
    lam = .01*a; p = a-.3*lam; B, bB = electron_bank(1, 1, p); l = np.array([lam, lam]); HB = np.kron(B, np.eye(4))+np.kron(np.eye(4), B); bb = [np.kron(bB[0], np.eye(4)), np.kron(np.eye(4), bB[0])]
    return law(H-p*S, b, HB, bb, l, np.zeros(2), 0)[0]/e_bound(l, p)
v = [q for q in r if q[0] > 1 or q[1] < -q[2]]; print("3. two banks, %d junctions with up to 3+2 sites, T = 0 and T > 0: difference/bound between %.1e and %.3f, violations %d" % (len(r), min(q[0] for q in r), max(q[0] for q in r), len(v)))
if v: bad.append("two banks")
for k in ("repulsive", "spin field", "pair hopping of the wrong sign", "hopping not time-reversal invariant"):
    q = [crossing(k) for _ in range(40)]; print("   CONTROL bank A %s, pin next to its level crossing: largest difference/bound %.1f" % (k, max(q))); con.append(max(q) > 1)
q = [junction(1, 1, 1, T=0, x=.02) for _ in range(40)]; q = max(abs(a[1]+a[4]/2)/a[3] for a in q); print("   CONTROL amplitude l m m' instead of 2 l m m': %.1f times the bound" % q); con.append(q > 1)
# 4. area: the same junction with N = 1..5 contact bonds, pairs, strongly coupled inside the banks
h, lam, T = 1., .05, 0; o = []
for N in range(1, 6):
    s = np.random.default_rng(5); lo = np.array([[0, 1.], [0, 0]]); b = [kron(*([np.eye(2)]*x+[lo]+[np.eye(2)]*(N-x-1))) for x in range(N)]; H = np.zeros((2**N, 2**N), complex)
    for x in range(N):
        H -= h*s12(b[x])[0]+.7*b[x].T@b[x]
        if x: H -= 2*(b[x].T@b[x-1]+b[x-1].T@b[x])
    l = np.full(N, lam); D = [law(H, b, H, b, l, np.full(N, p), T)[0] for p in (0, np.pi/2, np.pi)]; o.append(max(D)/N/(lam**2/(h-2*lam)))
print("4. error per contact bond in units of lam^2/(h - 2 lam), N = 1..5:", " ".join("%.3f" % a for a in o), "(bound 5.1)")
if max(o) > 5.1 or o[-1] > 1.5*max(o[:3]): bad.append("area")
# 5. second harmonic, and h -> 0 at fixed lam
for lam in (.01, .03):
    P = np.arange(32)*2*np.pi/32; N = 3; b3 = b[:]; lo = np.array([[0, 1.], [0, 0]]); b3 = [kron(*([np.eye(2)]*x+[lo]+[np.eye(2)]*(N-x-1))) for x in range(N)]
    def chain(h): return -sum(h*s12(c)[0]+.7*c.T@c for c in b3)-2*sum(b3[x].T@b3[x-1]+b3[x-1].T@b3[x] for x in range(1, N))+0j
    H = chain(1.); m = mean(H, 0, [s12(c)[0] for c in b3]); M = (m*m).mean(); y = lam/((1-2*lam)*M); K = np.kron(H, np.eye(8))+np.kron(np.eye(8), H)
    X = sum(np.kron(c.T, c) for c in b3); en = np.array([np.linalg.eigvalsh(K-lam*(np.exp(1j*p)*X+np.exp(-1j*p)*X.T))[0] for p in P]); c = np.fft.rfft(en).real*2/32
    q = 2*c[2]/c[1]; B = 3.25*y/(1-1.63*y); print("5. lam/h = %.2f: second harmonic/first = %+.4f, estimate (lam/h)(m+m') = %.4f, bound %.3f" % (lam, q, 2*lam*m.mean(), B))
    if abs(q) > B: bad.append("harmonic")
s1 = s12(lo)[0]; X = np.kron(lo.T, lo); K = -.002*(np.kron(s1, np.eye(2))+np.kron(np.eye(2), s1))      # one site per bank, m = 1/2
d = [F(K-.05*(np.exp(1j*p)*X+np.exp(-1j*p)*X.T), 0) for p in (0, np.pi)]; q = (d[1]-d[0])/(4*.05/4); print("   CONTROL lam = .05, pin h = .002: F(pi)-F(0) is %.3f of the cosine law" % q); con.append(q < .5)
# 6. search for the worst case, one site per bank (electrons): U, potentials, pins, lam/h, T, phase
def one(p):
    c, b = electrons(1); mk = lambda U, mu, h: -U*c[0].T@c[0]@c[1].T@c[1]-mu*(c[0].T@c[0]+c[1].T@c[1])-h*s12(b[0])[0]+0j
    ha, hb = 1., 1.+abs(p[4]); lam = .49/(1+np.exp(-p[5])); T = np.exp(p[6]) if p[6] > -6 else 0
    D = law(mk(abs(p[0]), p[1], ha), b, mk(abs(p[2]), p[3], hb), b, np.array([lam]), np.array([p[7]]), T)[0]; return D/e_bound(np.array([lam]), 1.)
best = 0
for s in range(6):
    p = rng.normal(size=8)*np.array([2, 1, 2, 1, .3, 2, 3, 2]); v = one(p); st = 1.
    for _ in range(500):
        q = p+st*rng.normal(size=8); u = one(q)
        if u > v: p, v, st = q, u, st*1.3
        else: st = max(st*.97, 1e-3)
    best = max(best, v)
print("6. worst case found by climbing: %.3f of the bound" % best)
if best > 1: bad.append("climb")
# 7. assumptions broken a little (pins h = 1, lam = .02, T = 0): size of cos phi in the energy divided by 2 lam sum m m', and second harmonic/main part of the current
def amplitude(H, V, lam, mm):      # V(phi) = contact; harmonics of the lowest energy
    en = np.array([np.linalg.eigvalsh(H-V(p))[0] for p in np.arange(16)*np.pi/8]); c = np.fft.rfft(en).real/8; return -c[1]/(2*lam*mm), 2*c[2]/c[1]
c, b = electrons(2); lam = .02; E16 = np.eye(16); par = np.diag([(-1.)**bin(i).count("1") for i in range(16)])
def dimer(U, pins=(1., 1.), t=.5): return sum(U[x]*(c[2*x].T@c[2*x]-np.eye(16)/2)@(c[2*x+1].T@c[2*x+1]-np.eye(16)/2)-pins[x]*s12(b[x])[0] for x in (0, 1))-t*sum(c[s].T@c[2+s]+c[2+s].T@c[s] for s in (0, 1))+0j
def broken(U, tau=0., pins=(1., 1.), t=.5):
    HA = dimer(U, pins, t); HB = dimer((-4., -4.), t=t); H = np.kron(HA, E16)+np.kron(E16, HB); o = [s12(x)[0] for x in b]; mm = (mean(HA, 0, o)*mean(HB, 0, o)).sum()
    X = sum(np.kron(x.T, x) for x in b); Y = sum(np.kron(c[j].T@par, c[j]) for j in range(4))      # pairs; single electrons, each with half the phase
    return amplitude(H, lambda p: lam*(np.exp(1j*p)*X+np.exp(-1j*p)*X.T)+tau*(np.exp(.5j*p)*Y+np.exp(-.5j*p)*Y.T), lam, mm)
for name, k in (("inside the class", dict(U=(-4., -4.))), ("repulsion .1 h on one side", dict(U=(.1, .1))), ("repulsion .2 h on one side", dict(U=(.2, .2))), ("one of two pins missing on one side", dict(U=(-4., -4.), pins=(1., 0.))), ("the same with hopping .1 h inside the banks", dict(U=(-4., -4.), pins=(1., 0.), t=.1)), ("the same with hopping .02 h", dict(U=(-4., -4.), pins=(1., 0.), t=.02)),
    ("single electrons with amplitude lam in addition, bound by 4 h", dict(U=(-4., -4.), tau=lam)), ("the same with amplitude 5 lam", dict(U=(-4., -4.), tau=5*lam)), ("single electrons with amplitude 5 lam, bound by h", dict(U=(-1., -1.), tau=5*lam))):
    q = broken(**k); print("7. %s: amplitude %.3f of the product of the surface amplitudes, second harmonic %+.4f" % (name, *q))
print("controls that fail as they must: %d of %d; peak memory %.0f MB" % (sum(con), len(con), peak()))
print("RESULT: all passed" if not bad and all(con) else "RESULT: FAILED %s" % bad)
