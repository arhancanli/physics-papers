# Exact diagonalisation in the original electrons: two rungs, and a ring of four rungs with alternating rung energies and flux pi. FLOATING POINT. Units J_b = 2.
# The bounds are those of the paper for z = 2 neighbours instead of 6. Without arguments: four cases, each in its own process.
import sys, subprocess, resource, numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, scipy.linalg as la
if len(sys.argv) < 3:
    o = [subprocess.run([sys.executable, "-B", __file__, a, b], capture_output=True, text=True) for a, b in (("0.02", "0"), ("0.05", "0"), ("0.1", "0"), ("0.05", "1"))]
    for i, x in enumerate(o): print(x.stdout if i == 0 else x.stdout[x.stdout.index("\nt="):], x.stderr, sep="", end="")
    print("CONSISTENT" if all(x.returncode == 0 and "within all bounds: True" in x.stdout for x in o) else "NOT CONSISTENT"); sys.exit()
def mem():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == "darwin" else 1024)
    if m > 400: sys.exit("memory %d MB" % m)
    return m
class Sys:
    def __init__(s, n, bonds):
        s.n, s.bonds, s.m = n, bonds, 4*n; s.dim = 1 << s.m; st = np.arange(s.dim); s.c = []; s.st = st
        for a in range(s.m):
            occ = st[(st >> a & 1) == 1]; par = np.zeros(len(occ), int); low = occ & ((1 << a)-1)
            while low.any(): par ^= low & 1; low = low >> 1
            s.c.append(sp.csr_matrix((1.-2*par, (occ ^ (1 << a), occ)), shape=(s.dim, s.dim)))
        s.nn = [(st >> a & 1).astype(float) for a in range(s.m)]; I = sp.identity(s.dim, format="csr"); s.I = I
        s.N = [sum(s.nn[4*R+i] for i in range(4)) for R in range(n)]; c = s.c; s.De = []; s.Ps = []; s.P = []; s.tau = []; s.S1 = []; s.S3 = []; s.rs = []
        for R in range(n):
            a, b, d, e = [c[4*R+i] for i in range(4)]                       # 1up 1dn 2up 2dn
            De = (a@e-b@d)/2**.5; s.De.append(De); ps = sp.diags((s.N[R] == 2)*1.)@(De.T@De); e0 = sp.diags((s.N[R] == (0 if R % 2 == 0 else 4))*1.)
            P = (ps+e0).tocsr(); tau = (ps-e0).tocsr()/2; s.Ps.append(ps); s.P.append(P); s.tau.append(tau); s.S1.append((P@(De+De.T)@P).tocsr()/2); s.S3.append(tau*(-1)**R)
            fl = a.T@b@e.T@d; sz = (s.nn[4*R]-s.nn[4*R+1])*(s.nn[4*R+2]-s.nn[4*R+3])/4; s.rs.append((fl+fl.T)/2+sp.diags(sz))
    def Nn(s, R): return s.N[R] if R % 2 == 0 else 4-s.N[R]                 # number after the renaming on odd rungs
    def set(s, t, u, f):
        s.t, s.u, s.f = t, u, f; U = 2*u; eps = f+(U+2)/2; h = sp.csr_matrix((s.dim, s.dim)); d = np.zeros(s.dim); s.T = []; s.A = []; s.Y = []; s.Ki = []
        for R in range(s.n):
            h = h + 8/3*s.rs[R]
            for l in (0, 2): d += U*(s.nn[4*R+l]-.5)*(s.nn[4*R+l+1]-.5)
            d += eps*(-1)**R*(s.N[R]-2) - (U/2-2*eps+f)
        s.F = sum(f*(s.Nn(R)-1) for R in range(s.n)); kod = lambda R: np.where(s.Nn(R) == 1, 1., 2*u+3.)
        for (R, Q, sg) in s.bonds:
            T = sum(s.c[4*R+i].T@s.c[4*Q+i] for i in range(4)); T = (-t*sg*(T+T.T)).tocsr(); s.T.append(T); A = (T@s.P[R]@s.P[Q]).tocsr(); s.A.append(A)
            Ki = sp.diags(1/(kod(R)+kod(Q))); s.Ki.append(Ki); s.Y.append((-Ki@A).tocsr()); h = h+T
        s.H = (h+sp.diags(d)).tocsr(); s.K = 2*t*t; v = 1/(2*u+3); s.B = (3-v)/2; s.a = ((5+v)/2+2/(u+2))/2; s.D = (5+v-4/(u+2))/4
    def dressed(s, phi, x):                                                # S~_phi x
        y = sum(phi[R]*(s.S1[R]@x) for R in range(s.n))
        for (R, Q, _), Y in zip(s.bonds, s.Y):
            O = lambda z: phi[R]*(s.S1[R]@z)+phi[Q]*(s.S1[Q]@z)
            y = y + Y@O(x) + O(Y.T@x)
        return y
def nrm(M): return np.linalg.norm(M.toarray() if sp.issparse(M) else M, 2)
two = Sys(2, [(0, 1, 1.)]); two.set(1., 0., 0.); P = two.P; od = [sp.diags((two.N[R] % 2 == 1)*1.) for R in (0, 1)]; I = two.I; PP = P[0]@P[1]; T = two.T[0]; G0 = I-P[0]-od[0]
R_ = (I-PP)@T@(I-PP); mv = od[1]@(I-od[0])@T@od[0]@(I-od[1])
print("norms t=1,U=0: A %.5f Y %.5f h/2 %.5f R %.5f TP %.5f GTO %.5f T %.5f move %.5f" % tuple(map(nrm, (two.A[0], two.Y[0], two.A[0].T@two.Ki[0]@two.A[0]/2, R_, T@P[0], G0@T@od[0], T, mv))))
for u in (0., .4, 1.):
    two.set(.1, u, 0.); S1, S3, ta = two.S1, two.S3, two.tau; h = two.A[0].T@two.Ki[0]@two.A[0]; c1, c2 = [S3[i]@S1[i]-S1[i]@S3[i] for i in (0, 1)]
    form = two.K*(S1[0]@S1[1]-c1@c2-two.D*S3[0]@S3[1]-two.B/4*(ta[0]@P[1]+P[0]@ta[1])+two.a/4*P[0]@P[1]); print("u=%.1f  |h_b - formula| = %.1e  D=%.5f" % (u, abs(h-form).max(), two.D), end="; ")
print()
sg = lambda L: (-1)**(L//2-1)
al, yy, eta, rho, mm = 2.2883, 1.1206, 1.2677, 3.5193, 3.0001
del two, R_, mv, T, PP, G0, od, P, h, form, S1, S3, ta, c1, c2
ring = Sys(4, [(0, 1, 1.), (1, 2, 1.), (2, 3, 1.), (3, 0, sg(4))]); z = 2; M = 4
Nl = [sum(ring.nn[4*R+2*l+s_] for R in range(4) for s_ in (0, 1)) for l in (0, 1)]; Sz = sum(ring.nn[4*R+2*l]-ring.nn[4*R+2*l+1] for R in range(4) for l in (0, 1))
sec = lambda a, b, m: np.where((Nl[0] == a)&(Nl[1] == b)&(Sz == m))[0]
# exact magnet on the ring
def magnet(D):
    H = np.zeros((16, 16))
    for i in range(4):
        j = (i+1) % 4
        for s_ in range(16):
            a, b = s_ >> i & 1, s_ >> j & 1; H[s_, s_] -= D*(a-.5)*(b-.5)
            if a != b: H[s_ ^ (1 << i) ^ (1 << j), s_] += .5
    return np.linalg.eigvalsh(H)[-1]/4
rng = np.random.default_rng(5)
for t, u in [(float(sys.argv[1]), float(sys.argv[2]))]:
    f = -z*((3-1/(2*u+3))/2)*t*t/4; ring.set(t, u, f); s = ring; H = s.H; K = s.K; D = s.D
    # identity of Lemma 4.1 on a random vector
    x = rng.normal(size=s.dim); x /= np.linalg.norm(x); ph = rng.normal(size=4); S = lambda y: s.dressed(ph, y); lhs = H@S(x)-S(H@x); rhs = s.F*S(x)-S(s.F*x); parts = []
    for i, (R, Q, _) in enumerate(s.bonds):
        O = lambda y: ph[R]*(s.S1[R]@y)+ph[Q]*(s.S1[Q]@y); A, Y, Ki = s.A[i], s.Y[i], s.Ki[i]; h = lambda y: A.T@(Ki@(A@y)); rhs = rhs+O(h(x))-h(O(x))+A@O(Y.T@x)-Y@O(A.T@x)
        PPx = lambda y: s.P[R]@(s.P[Q]@y); Rb = lambda y: (lambda w: w-PPx(w))(s.T[i]@(y-PPx(y))); rhs = rhs+Rb(S(x))-S(Rb(x))
        for j, (R2, Q2, _) in enumerate(s.bonds):
            if j != i:
                O2 = lambda y: ph[R2]*(s.S1[R2]@y)+ph[Q2]*(s.S1[Q2]@y); Dj = lambda y: s.Y[j]@O2(y)+O2(s.Y[j].T@y); AA = lambda y: A@y+A.T@y; rhs = rhs+AA(Dj(x))-Dj(AA(x))
    idn = np.linalg.norm(lhs-rhs)/np.linalg.norm(lhs)
    g0 = sec(4, 4, 0); w, V = sl.eigsh(H[g0][:, g0], k=2, which="SA", tol=1e-13); k = np.argmin(w); E0 = w[k]; Om = np.zeros(s.dim); Om[g0] = V[:, k]
    low = {n: sl.eigsh(H[q][:, q], k=1, which="SA", return_eigenvectors=False)[0]-E0 for n, q in (("33", sec(3, 3, 0)), ("55", sec(5, 5, 0)), ("43", sec(4, 3, 1)))}
    ev = lambda X: float(Om@(X@Om)); OR = [((s.N[R] % 2) == 1)*1. for R in range(4)]
    p = 1-np.mean([ev(s.P[R]) for R in range(4)]); od_ = [float(Om@(OR[R]*Om)) for R in range(4)]; g = max(p-od_[0], 0)**.5; q0 = p**.5
    q1 = float(np.sum(OR[0]*OR[1]*Om**2))**.5; q2 = float(np.sum(OR[0]*OR[2]*Om**2))**.5; r = ev(s.S1[0]@s.S1[1]); r3 = -ev(s.S3[0]@s.S3[1]); es = magnet(D)
    print("\nt=%.2f (t/J=%.4f) u=%.0f: identity 4.1 rel. error %.0e; E(other N)-E0 over K: %s; gap %.2f K; p/K %.3f g %.2e (bound %.2e) q1 %.3e (%.3e) q2 %.2e (%.2e)" % (t, t*3/8, u, idn, {a: round(float(b/K), 2) for a, b in low.items()}, (max(w)-E0)/K, p/K, g, .5*z**.5*rho*t*q0, q1, (al*t+4*2**.5*t*g)/2+z**.5*al*t*q0+4*z**.5*t*g, q2, z**.5*al*t*q0+4*z**.5*t*g))
    trial = E0/(M*K)+es+z*s.a/8; loc = z/2*(2*r+D*r3)-es
    print("  E0/KM + e* + za/8 = %+.5f ; (z/2)(2r+D r3) - e* = %+.5f ; r %.5f r3 %.5f" % (trial, loc, r, r3))
    waves = {0: [np.ones(4)/2], 1: [np.array([1, 0, -1, 0])/2, np.array([0, 1, 0, -1])/2], 2: [np.array([1, -1, 1, -1])/2]}
    yt = yy*t; np_ = z/2*2*(z-1); nb = z/2*(2*z-1); af = abs(f); sq = 2**.5
    def dbound(q0, g, q1, q2, pp): return (K*s.B/8*z*pp + np_*4*al*yy*t*t*pp + nb*4*yt*q1*eta*K + nb*4*al*yy**2*t**3*q1 + np_*(3*z-2)*4*al*yy**2*t**3*q0 + z/2*(2*mm*t*pp+rho*t*q1*g/sq) + (np_*24+z/2*16)*rho*yy*t*t*(q2+sq*g) + nb*(3*z-2)*8*rho*yy**2*t**3*q0 + z/2*16*yt*q1*af+nb*12*yt**2*af)/K
    fine = idn < 1e-10 and min(low.values()) > 0
    for q in waves:
        C = sum(2*(lambda v: v@(H@v)-E0*(v@v))(s.dressed(f_, Om)) for f_ in waves[q]); gm = np.cos(q*np.pi/2); main = z*((r+D*r3)+gm*(D*r+r3))
        C0 = sum(2*(lambda v: v@(H@v)-E0*(v@v))(sum(f_[R]*(s.S1[R]@Om) for R in range(4))) for f_ in waves[q])
        fine &= C/K-main <= dbound(q0, g, q1, q2, p)
        print("  q=%d: double commutator/K dressed %.4f, main term %.4f, error %+.4f, bound of the error %.3f ; undressed error %+.3f" % (q, C/K, main, C/K-main, dbound(q0, g, q1, q2, p), C0/K-main))
    # words
    l = 3.; ka = 4*(1-np.exp(-2*l)); i0 = 1-np.exp(-l); B = {-1: sec(3, 3, 0), 1: sec(5, 5, 0)}; Eb = {}; Pj = {}; St = [s.dressed(np.eye(4)[R], Om) for R in range(4)]
    W = {(R, sg_): np.zeros(len(B[sg_])) for R in range(4) for sg_ in B}; pairs = [(0, 3, 1), (3, 0, -1), (1, 2, -1), (2, 1, 1)]
    for sg_ in B:
        a_, vb = la.eigh(H[B[sg_]][:, B[sg_]].toarray(), overwrite_a=True, check_finite=False); eb_ = a_-E0; Eb[sg_] = (eb_, None)
        for R in range(4): Pj[R, sg_] = vb.T@St[R][B[sg_]]
        for (i, j, sn) in pairs:
            first, second = (i, j) if sg_ < 0 else (j, i)                 # creators: pair (j*, i*) with the sign of (i, j)
            lay, sz = second//2, 1 if second % 2 == 0 else -1; q = sec(4+sg_*(lay == 0), 4+sg_*(lay == 1), sg_*sz); ea, va = la.eigh(H[q][:, q].toarray(), overwrite_a=True, check_finite=False); ea = ea-E0
            lam = 1+ea[None, :]-eb_[:, None]/2; X0 = np.exp(-l*eb_/2)[:, None]-np.exp(-l*(1+ea))[None, :]; w_ = np.where(abs(lam) > 1e-9, X0/np.where(abs(lam) > 1e-9, lam, 1), l*np.exp(-l*eb_/2)[:, None])
            for R in range(4):
                c1, c2 = s.c[4*R+first], s.c[4*R+second]; c1, c2 = (c1, c2) if sg_ < 0 else (c1.T.tocsr(), c2.T.tocsr()); al_ = va.T@((c2@Om)[q]); mid = vb.T@(c1[B[sg_]][:, q]@va); mid *= w_; W[R, sg_] += sn*t*(mid@al_)
            del ea, va, w_, X0, lam, mid
        del vb
    emax = 0
    for R in range(4):
        for Q in range(4):
            ov = sum(Pj[R, sg_]@W[Q, sg_] for sg_ in B); emax = max(emax, abs(ov*sq/(t*ka)-ev(s.S1[R]@s.S1[Q])))
    n = .5+z*yt/2; zz = max(z*yt/2, q0/2+yt/2+z*yt*q0); tb = 4*z**.5*t
    hs = z/2*eta*K+af+z/2*(2*z-1)*rho*yy*t*t*(1+sq*q0)+z*sq*rho*t*q0+z*al*yy*t*t*q1+z*(z-1)*3**.5*al*yy*t*t*q0+3*z*yt*af
    hx = max(np.linalg.norm(H@St[R]-E0*St[R]) for R in range(4)); eb = sq/ka*(2*hs*(l-1+np.exp(-l))+i0*(4*q0*zz+4*n*g)+6*n*tb*q0+2*zz*tb+2*n*af+2*n*tb**2+(.5+z*yt/2)*g/sq)+z/2*yt*q1
    Xq = [sum(2*sum(np.sum((sum(f_[R]*W[R, sg_] for R in range(4)))**2/Eb[sg_][0]) for sg_ in B) for f_ in waves[q]) for q in waves]
    print("  |H S~ Omega| %.2e (bound h* %.2e); word error max %.2e (bound %.2e); infrared sums q=1: %.4f <= %.4f, q=2: %.4f <= %.4f (bound of a: %.3f)" % (hx, hs, emax, eb, Xq[1], ka/2, Xq[2], ka/4, 128*l*i0**2*t*t))
    Q = sum(s.P[R]@(s.De[R]@(s.P[R]@Om)) for R in range(4)); Dt = sum(s.De[R]@Om for R in range(4)); DP = sum(s.De[R]@(s.P[R]@Om) for R in range(4)); a0 = Q@Q/16
    m2 = sum(s.S1[R]@Om for R in range(4)); print("  M^-2<D*D> %.5f ; a0^2 %.5f ; 2m^2 %.5f ; with D P %.5f >= a0^2-g %.5f ; (sqrt(a0^2-g)-q0)^2 %.5f ; peak MB %d" % (Dt@Dt/16, a0, 2*(m2@m2)/16, DP@DP/16, a0-g, max(0, max(a0-g, 0)**.5-q0)**2, mem()))
    fine &= hx <= hs and emax <= eb and Xq[1] <= ka/2+512*l*i0**2*t*t and Xq[2] <= ka/4+512*l*i0**2*t*t and DP@DP/16 >= a0-g and Dt@Dt/16 >= max(0, max(a0-g, 0)**.5-q0)**2
    fine &= g <= .5*z**.5*rho*t*q0 and q1 <= (al*t+4*2**.5*t*g)/2+z**.5*al*t*q0+4*z**.5*t*g and q2 <= z**.5*al*t*q0+4*z**.5*t*g
    print("  within all bounds:", bool(fine))
