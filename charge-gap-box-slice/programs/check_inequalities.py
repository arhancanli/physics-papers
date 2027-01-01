"""Check of the inequalities on random small systems (floating point).
Full space of 2^n states, operators as Kronecker products, scipy.linalg.expm for
every time step, Gauss-Legendre quadrature between the break points.
usage: python check_inequalities.py SEED SYSTEMS VMAX     (VMAX in units of t; 2 = range of the theorems)
"""
import sys, resource
import numpy as np
from scipy.linalg import expm
seed, systems, vmax = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
rng = np.random.default_rng(seed)
b1 = np.array([[0., 1.], [0., 0.]])
GL = np.polynomial.legendre.leggauss(14)

def op(n, x, o):
    return np.kron(np.kron(np.eye(2**x), o), np.eye(2**(n-x-1)))

class System:
    def __init__(s, n, thermal):
        s.n, s.thermal = n, thermal
        s.b = [op(n, x, b1) for x in range(n)]
        s.c = [m.T for m in s.b]
        s.num = [c @ b for c, b in zip(s.c, s.b)]
        pairs = {(int(rng.integers(0, x)), x) for x in range(1, n)}
        pairs |= {(x, y) for y in range(n) for x in range(y) if rng.random() < .3}
        s.t = {p: rng.uniform(.2, 1.5) for p in pairs}
        edge = rng.random() < .5
        s.V = {}
        for p, t in s.t.items():
            r = rng.choice([-1., 1.]) if edge else rng.uniform(-1, 1)
            if vmax > 2: r = abs(r) if not edge else 1.
            s.V[p] = vmax*t*r
        u = rng.uniform(-2, 2, n)*rng.choice([0., 1., 1.])
        H = sum(u[x]*s.num[x] for x in range(n))
        for (x, y), t in s.t.items():
            H = H - t*(s.c[x] @ s.b[y] + s.c[y] @ s.b[x]) + s.V[x, y]*s.num[x] @ s.num[y]
        Nop = sum(s.num); diag = np.rint(np.diag(Nop)).astype(int)
        E = []
        for N in range(n+1):
            i = np.where(diag == N)[0]; w, v = np.linalg.eigh(H[np.ix_(i, i)]); E.append(w[0])
            if N == 0: store = {}
            store[N] = (i, v[:, 0])
        s.E = np.array(E)
        s.N = int(rng.integers(1, n))
        if thermal:
            s.beta = rng.uniform(.5, 5); s.scale = s.beta/4.2
            s.A = H - s.E.min()*np.eye(2**n)
            s.Z = np.trace(expm(-s.beta*s.A))
        else:
            s.scale = 1.
            i, v = store[s.N]; s.f = np.zeros(2**n); s.f[i] = np.abs(v)
            mu = (s.E[s.N+1]-s.E[s.N-1])/2
            s.A = H - mu*Nop - (s.E[s.N]-mu*s.N)*np.eye(2**n)
        s.cache = {}
    def U(s, tau):
        k = round(tau, 13)
        if k not in s.cache: s.cache[k] = expm(-tau*s.A)
        return s.cache[k]
    def corr(s, ops):
        """time-ordered expectation; ops = list of (matrix, time); ties keep the given order"""
        ops = sorted(ops, key=lambda p: -p[1])
        if s.thermal:
            M = ops[0][0]
            for (o0, t0), (o1, t1) in zip(ops, ops[1:]): M = M @ s.U(t0-t1) @ o1
            return np.sum(M*s.U(s.beta-(ops[0][1]-ops[-1][1])).T)/s.Z
        v = ops[-1][0] @ s.f
        for (o1, t1), (o0, t0) in zip(ops[::-1], ops[::-1][1:]): v = o0 @ (s.U(t0-t1) @ v)
        return s.f @ v
    def G(s, X, Y):
        return max(s.corr([(s.c[X[0]], X[1]), (s.b[Y[0]], Y[1])]), 0.)
    def four(s, X, Y, P, Q):
        return s.corr([(s.c[X[0]], X[1]), (s.b[Y[0]], Y[1]), (s.c[P[0]] @ s.b[Q[0]], P[1])])

worst = dict(identity=0., pointwise=-9., surface=-9., tight1=9., products=0., slice=0., convex=9.)
viol = dict(pointwise=0, surface=0, products=0, slice=0, convex=0); boxes = 0
for it in range(systems):
    for thermal in (False, True):
        n = int(rng.integers(4, 7)); S = System(n, thermal); sc = S.scale
        if not thermal:
            d = np.diff(S.E, 2).min(); worst['convex'] = min(worst['convex'], d); viol['convex'] += d < -1e-9
        occ = [S.corr([(m, 0.)]) for m in S.num]
        for _ in range(3):
            B = sorted(rng.choice(n, 2, replace=False).tolist())
            s1, s2 = -rng.uniform(.1, 1)*sc, rng.uniform(.1, 1)*sc
            X = (int(rng.choice(B)), rng.uniform(s1, s2))
            y = int(rng.integers(0, n))
            if y in B: ty = s2+rng.uniform(.02, 1)*sc if rng.random() < .5 else s1-rng.uniform(.02, 1)*sc
            else: ty = rng.uniform(s1-sc, s2+sc)
            Y = (y, ty); g = S.G(X, Y); boxes += 1
            def face(sig):
                C, up, lo = 0., 0., 0.
                for z in B:
                    Z = (z, sig); P = S.G(X, Z)*S.G(Z, Y); nz = occ[z]
                    cz = S.corr([(S.c[X[0]], X[1]), (S.b[y], ty), (S.num[z], sig)]) - g*nz
                    hi, low = 2*np.sqrt(g*(1-nz)*P)-P, P-2*np.sqrt(g*nz*P)
                    e = max(cz-hi, low-cz)/g
                    worst['pointwise'] = max(worst['pointwise'], e); viol['pointwise'] += e > 1e-9
                    C += cz; up += hi; lo += low
                return C, up, lo
            C2, up2, _ = face(s2); C1, _, lo1 = face(s1)
            exact, bound = C2-C1, up2-lo1
            br = sorted({s1, s2, X[1]} | ({ty} if s1 < ty < s2 else set()))
            cut = [(z, w, S.t[min(z, w), max(z, w)]) for z in B for w in range(n)
                   if w not in B and (min(z, w), max(z, w)) in S.t]
            k = {(z, w): S.corr([(S.c[z] @ S.b[w], 0.)]) for z, w, _ in cut}
            for l, r in zip(br, br[1:]):
                for xi, wi in zip(*GL):
                    sig = (l+r)/2+(r-l)/2*xi; we = (r-l)/2*wi
                    gx = {z: S.G(X, (z, sig)) for z in {q for c in cut for q in c[:2]}}
                    gy = {z: S.G((z, sig), Y) for z in gx}
                    for z, w, t in cut:
                        kk = k[z, w]
                        out = S.four(X, Y, (w, sig), (z, sig))-g*kk
                        inn = S.four(X, Y, (z, sig), (w, sig))-g*kk
                        Ro, Ri = gx[z]*gy[w], gx[w]*gy[z]
                        for c, R in ((out, Ro), (inn, Ri)):
                            e = (abs(c-R)-2*np.sqrt(g*kk*R))/g
                            worst['pointwise'] = max(worst['pointwise'], e); viol['pointwise'] += e > 1e-9
                        exact += we*t*(out-inn)
                        bound += we*t*(Ro+2*np.sqrt(g*kk*Ro)+2*np.sqrt(g*kk*Ri)-Ri)
            worst['identity'] = max(worst['identity'], abs(exact-g)/g)
            e = (g-bound)/g
            worst['surface'] = max(worst['surface'], e); viol['surface'] += e > 1e-7
            for _ in range(6):
                P3 = [(int(rng.integers(0, n)), rng.uniform(-1.9, 1.9)*sc) for _ in range(3)]
                r = S.G(P3[0], P3[2])*S.G(P3[2], P3[1])/S.G(P3[0], P3[1])/(np.sqrt(occ[P3[2][0]])+np.sqrt(1-occ[P3[2][0]]))**2
                worst['products'] = max(worst['products'], r); viol['products'] += r > 1+1e-9
            if not thermal:
                x, yy = rng.integers(0, n, 2); T, T0 = rng.uniform(.05, 2, 2)
                for sg in (1, -1):
                    a = [(int(x), sg*T), (int(yy), -sg*T0)]
                    q = sum(np.sqrt((occ[z] if sg > 0 else 1-occ[z])*S.G(a[0], (z, 0.))*S.G((z, 0.), a[1])) for z in range(n))
                    r = S.G(*a)/(4*q*q); worst['slice'] = max(worst['slice'], r); viol['slice'] += r > 1+1e-9
worst.pop('tight1')
print(f"seed {seed}, {systems} ground states and {systems} thermal states, 4 to 6 sites, |V| <= {vmax} t, boxes {boxes}")
print("largest (pointwise = four-point and one-site inequalities, surface = Theorem 5: left minus right over g; products = Theorem 2, slice = iteration step of Theorem 1: ratio to the bound; convex: smallest)")
print({k: float(f"{v:.3g}") for k, v in worst.items()})
print("violations", {k: int(v) for k, v in viol.items()})
print("peak MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
