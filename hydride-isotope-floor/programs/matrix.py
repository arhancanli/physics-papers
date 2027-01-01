#!/usr/bin/env python3
"""Program 1. Transition temperature of the linearized Eliashberg equations, symmetric matrix on positive frequencies.
Bands i with densities d_i; phonon channels p with force constants K_p (2 x 2: heavy, light atom) and couplings u_p[i][j].
V_ij(nu) = sum_p <u, (K_p + M nu^2)^-1 u>, lam_ij = V_ij d_j. Repulsion U_ij constant up to a sharp edge W (pairing sum only).
T_c = largest temperature with an eigenvalue >= 0 of the matrix; also checks the inequalities of the paper on random models."""
import os, sys, math, resource
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ.setdefault(v, "1")
import numpy as np
PI = math.pi
class Model:
    soft = False                                                    # True: repulsion times f(w_n) f(w_m), f(w) = (1+(w/W)^2)^(-1/2), no sharp edge
    def __init__(s, d, K, u, M, U, W): s.d, s.K, s.u, s.M, s.U, s.W = np.array(d, float), np.array(K, float), np.array(u, float), np.array(M, float), np.array(U, float), float(W)
    def masses(s, h, l): x = Model(s.d, s.K, s.u, [s.M[0]*h, s.M[1]*l], s.U, s.W); x.soft = s.soft; return x
    def V(s, nu):                                                   # pair interaction V_ij at the real frequencies nu
        nu2 = np.atleast_1d(nu)**2; out = np.zeros((len(s.d), len(s.d), len(nu2)))
        for K, u in zip(s.K, s.u):
            A, B, C = K[0, 0]+s.M[0]*nu2, K[1, 1]+s.M[1]*nu2, K[0, 1]; D = A*B-C*C
            out += (u[:, :, 0, None]**2*B-2*u[:, :, 0, None]*u[:, :, 1, None]*C+u[:, :, 1, None]**2*A)/D
        return out
    def moment(s):                                                  # upper estimate of the scale of T_c
        m = np.zeros((len(s.d),)*2)
        for u in s.u: m += u[:, :, 0]**2/s.M[0]+u[:, :, 1]**2/s.M[1]
        q = np.sqrt(s.d); return math.sqrt(np.linalg.eigvalsh(m*q[:, None]*q)[-1])
def count(T, W): return int(math.floor(W/(2*PI*T)+.5+1e-10))
def matrix(m, T, zcut=False):
    N = count(T, 20*m.W if m.soft else m.W); b = len(m.d); n = np.arange(N); f = 1/np.sqrt(1+(PI*T*(2*n+1)/m.W)**2) if m.soft else np.ones(N); V = m.V(2*PI*T*np.arange(2*N+1)); q = np.sqrt(m.d)
    lam = V*m.d[None, :, None]; A = np.zeros((b*N, b*N)); diff, tot = np.abs(n[:, None]-n), n[:, None]+n+1
    for i in range(b):
        c = np.cumsum(lam[i].sum(0)); z = 2*n+1+2*c[:N]-c[0]          # self-energy: all frequencies
        if zcut: z = z-np.array([lam[i].sum(0)[N-k:N+k+1].sum() for k in n])
        for j in range(b):
            A[i*N:(i+1)*N, j*N:(j+1)*N] = (V[i, j][diff]+V[i, j][tot]-2*m.U[i, j]*f[:, None]*f)*q[i]*q[j]
        A[range(i*N, (i+1)*N), range(i*N, (i+1)*N)] -= z
    return A
def top(m, T, zcut=False): return -1e9 if count(T, m.W) == 0 else np.linalg.eigvalsh(matrix(m, T, zcut))[-1]
def tc(m, zcut=False, nmax=250, tol=1e-9):
    """largest T with top >= 0; inside each interval of constant N: both ends and two inner points"""
    start = .25*m.moment() if len(m.d) == 1 else 9e9              # several bands: unequal repulsion can pair by itself, no phonon bound
    for N in range(1, nmax+1):
        R, Lf = m.W/(PI*(2*N-1)), m.W/(PI*(2*N+1))*(1+1e-9)
        if Lf > start: continue
        pts = [R, (R*R*Lf)**(1/3), (R*Lf*Lf)**(1/3), Lf]
        for k, T in enumerate(pts):
            if top(m, T, zcut) >= 0:
                if k == 0: return R
                lo, hi = T, pts[k-1]
                while hi/lo-1 > tol:
                    x = .5*(lo+hi); lo, hi = (x, hi) if top(m, x, zcut) >= 0 else (lo, x)
                return lo
    return 0.
def tc_soft(m):
    T = .2*m.moment()
    while T > .04 and top(m, T) < 0: T /= 1.1                       # below .04 the matrix gets too large; such cases are left out
    if T <= .04: return 0.
    lo, hi = T, 1.1*T
    while hi/lo-1 > 1e-9: x = .5*(lo+hi); lo, hi = (x, hi) if top(m, x) >= 0 else (lo, x)
    return lo
def rand_model(r, b, rep=1.):
    d = np.exp(r.uniform(-1.5, 1.5, b)); d /= d.sum(); K = []; u = []
    for _ in range(2):
        g = r.normal(size=(2, 2)); K.append(g@g.T*r.uniform(.2, 2)+.15*np.eye(2)); x = r.normal(size=(b, b, 2))*np.exp(r.normal()*.5); u.append((x+x.transpose(1, 0, 2))/2)
    U = r.uniform(0, rep)*np.abs(r.normal(size=(b, b))); return Model(d, K, u, [r.uniform(2, 12), 1.], (U+U.T)/2, r.uniform(1.5, 9))
def modes(lamH, lamL, OH, OL, mu, W, d=None):                      # decoupled heavy and light modes; symmetric couplings given as lam
    lamH, lamL, mu = np.atleast_2d(lamH), np.atleast_2d(lamL), np.atleast_2d(mu); b = len(lamH); d = np.ones(b) if d is None else np.array(d, float); u = np.zeros((1, b, b, 2))
    u[0, :, :, 0] = np.sqrt(lamH)*OH; u[0, :, :, 1] = np.sqrt(lamL)*OL; return Model(d, [np.diag([OH**2, OL**2])], u, [1., 1.], mu, W)
def quad(m, c=2.):                                                  # T_c of the four crystals: (heavy, light) masses times 1 or c
    return [tc(m.masses(h, l)) for h, l in ((1, 1), (1, c), (c, 1), (c, c))]
SAME = lambda x: [[x, 0], [0, x]]; CROSS = lambda x: [[0, x], [x, 0]]
ROWS = {"A": modes(0., 2., .3, 1., 0., 5.), "B": modes(1., 1., .2, 1., 0., 5.), "C": modes(1., 1., .2, 1., .1, 5.), "D": modes(CROSS(.5), SAME(1.5), .3, 1., SAME(.3), 5.),
 "E": modes(CROSS(1.455), SAME(2.899), .812, 1., [[.194, .968], [.968, .194]], 3.), "F": modes(CROSS(.641), SAME(.567), .146, 1., [[.846, .969], [.969, .846]], 10.)}
def peak(): x = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; return x/1048576 if sys.platform == "darwin" else x/1024

good = True
def check(name, ok):
    global good; good &= bool(ok); print(("ok " if ok else "BROKEN ")+name, flush=True)
def main(models=300):
    r = np.random.default_rng(20270101); lemma = allm = light = inv = soften = 9.; stiff = 9.; n = 0; ends = []; s2 = math.sqrt(2)
    while n < models:
        b = 1+n % 3; m = rand_model(r, b); c = float(np.exp(r.uniform(.05, 1.1))); T0 = tc(m, nmax=40)
        if T0 == 0: continue
        n += 1; T = T0*r.uniform(.6, 1.3); big = m.masses(c, c); lemma = min(lemma, top(big, T/math.sqrt(c))-top(m, T)); allm = min(allm, tc(big)/T0*math.sqrt(c))
        if b == 1:
            m1 = Model(m.d, m.K, m.u, m.M, [[r.uniform(0, 1)*m.V(s2*m.W)[0, 0, 0]]], m.W); T1 = tc(m1, nmax=40)
            if T1: q = tc(m1.masses(1, c))/T1; light = min(light, q*math.sqrt(c)); inv = min(inv, 1-q)
            if T1:                                                  # force constants of the heavier crystal smaller (allowed) or larger (control)
                K = [k-r.uniform(0, .95)*np.outer(v, v)/(v@np.linalg.solve(k, v)) for k, v in zip(m1.K, r.normal(size=(2, 2)))]
                soften = min(soften, tc(Model(m1.d, K, m1.u, [m1.M[0], m1.M[1]*c], m1.U, m1.W))/T1*math.sqrt(c)); stiff = min(stiff, tc(Model(m1.d, 1.3*m1.K, m1.u, [m1.M[0]*c, m1.M[1]*c], m1.U, m1.W))/T1*math.sqrt(c))
    check("%d random crystals with 1, 2, 3 bands: largest eigenvalue not lower at T/sqrt c, least difference %.1e" % (n, lemma), lemma > -1e-10)
    check("all masses times c: T_c ratio times sqrt c at least 1, least value %.8f" % allm, allm > 1-1e-7)
    check("light atoms only, one band, repulsion in the range of Theorem 2: least value %.8f, and T_c never rises (least drop %.1e)" % (light, inv), light > 1-1e-7 and inv > -1e-7)
    check("the same with smaller force constants in the heavier crystal: least value %.8f" % soften, soften > 1-1e-7)
    check("force constants 1.3 times larger in the heavier crystal: floor broken, value %.4f (must fail)" % stiff, stiff < .99)
    for k, m in ROWS.items():
        q = quad(m)
        for (h, l), t in zip(((1, 1), (1, 2), (2, 1), (2, 2)), q): print("TC %s %g %g %.8f" % (k, h, l, t))
        print("ROW %s light %.4f heavy %.4f all %.4f heavy in the deuteride %.4f" % (k, q[1]/q[0], q[2]/q[0], q[3]/q[0], q[3]/q[1]), flush=True); ROW[k] = q
    check("rows A to D above the floor for light atoms, all rows above it for all masses", all(ROW[k][1]/ROW[k][0] > .70710 for k in "ABCD") and all(q[3]/q[0] > .70710 for q in ROW.values()))
    check("two bands E, F: light atoms alone stay above the floor: refuted (must fail)", all(ROW[k][1]/ROW[k][0] < .70 for k in "EF"))
    check("and there heavier heavy atoms raise T_c of the deuteride", all(ROW[k][3] > ROW[k][1]/s2/(ROW[k][1]/ROW[k][0]) and ROW[k][3] > ROW[k][1] for k in "EF"))
    m = ROWS["C"]; h = m.masses(2, 2); h.U = h.U*1.5; x = tc(h)/ROW["C"][0]; check("repulsion 1.5 times larger for the heavy isotopes: ratio %.4f, floor broken (must fail)" % x, x < .70)
    x = [tc(k, True) for k in (modes(1., 1., .2, 1., .1, 1.5), modes(1., 1., .2, 1., .1, 1.5).masses(2, 2))]; check("self-energy summed only up to the edge 1.5: ratio %.4f, floor broken (must fail)" % (x[1]/x[0]), x[1]/x[0] < .7070)
    for W in (3., 5., 10.):                                    # one band, one mode, all masses doubled: two other ways to treat the edge
        for lam in (1., 2., 6.):
            out = []
            for kind in "SZ":
                best = (9., 0, 0, 0)
                for mu in (np.arange(0, .41, .02) if kind == "S" else (0., .05, .1)):
                    m = modes(0., lam, 1., 1., mu, W); m.soft = kind == "S"; g = tc_soft if m.soft else (lambda y: tc(y, True)); a = g(m)
                    if a > (.06 if kind == "S" else .02): best = min(best, (g(m.masses(2, 2))/a, mu, a, g(m.masses(2, 2))))
                out.append(best)
                if lam == 2.: key = "%s:%g:%g:%g" % (kind, lam, best[1], W); print("TC %s 1 1 %.8f\nTC %s 2 2 %.8f" % (key, best[2], key, best[3]))
            print("EDGE %g coupling %g: soft edge %.4f (mu %.2f), self-energy cut at the edge %.4f (mu %.2f)" % (W, lam, out[0][0], out[0][1], out[1][0], out[1][1]), flush=True)
    print("peak MB %.0f" % peak()); print("RESULT ALL PASSED" if good else "RESULT FAILED")
ROW = {}
if __name__ == "__main__": main()
