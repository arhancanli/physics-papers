# Program 1. Interval certificate for the square lattice, one kind of particle at rest, L even, L >= 2U+20.
# For every U in a cell [U1,U2]:  E_1 - E_0 >= (E_2 - E_0)/2 + d,  hence 2E_1 - E_2 - E_0 >= 2d.
# usage: certificate.py BINDIR TABLES U1 U2 STEP d [option]        (decimal numbers; the cells are [U1,U1+STEP], ...)
# Everything that decides is ball arithmetic (python-flint) or integer arithmetic (shapes.cpp, clusters.cpp). numpy only proposes trial vectors and trial numbers.
# Options (controls that must fail): "worse" = the upper bound of E_2 is raised by 0.1; "nopush" = theta := lambda(C); "noshape" = c(U) is halved.
import sys, os, math, subprocess, tempfile, time
import numpy as np
from flint import arb, arb_mat, acb, ctx, fmpq
ctx.prec = 80
L0, DM = 34, 14                      # torus of the Fourier sums; largest distance of two sites of a cluster (maximum norm)
UNIT = 10**12
PI = arb.pi()

# ---------- kernels of (mu + x A^2)^-1 and (mu + x A^2)^-2 on every torus with L >= 34 (Combes-Thomas for the images) ----------
KS = [(a, b) for a in range(L0//2+1) for b in range(a+1)]
_m = {}
for a in range(L0):
    for b in range(L0):
        p, q = min(a, L0-a), min(b, L0-b); k = (max(p, q), min(p, q)); _m[k] = _m.get(k, 0)+1
_c = [(2*PI*a/L0).cos() for a in range(L0)]
E2 = [(lambda z: z*z)(2*_c[a]+2*_c[b]) for a, b in KS]      # z*z, not z**2: the power of a ball around 0 is undefined
DIST = [(p, q) for p in range(DM+1) for q in range(p+1)]; DIX = {d: i for i, d in enumerate(DIST)}
COS = arb_mat(len(DIST), len(KS), [(_c[p*a % L0]*_c[q*b % L0]+_c[p*b % L0]*_c[q*a % L0])/2*_m[(a, b)]/(L0*L0) for p, q in DIST for a, b in KS])

def kernels(mu, xs):
    """tables over DIST of the kernels of (mu+xA^2)^-1 and ^-2 for all x in xs; radius covers every torus L >= 34"""
    xm = max(xs, key=lambda x: float(x.upper())); r = xm/mu
    E = float((1/(8*r)).sqrt().lower()); E = arb((E+math.sqrt(1+E*E))*(1-1e-9)); sh = (E-1/E)/2
    assert 4*r*sh*sh <= arb(1)/2 and r > 0 and mu > 0
    q = E**(-L0); tail = 2*8*q/(1-q)**2           # sum over the images of both tori, without the factor E^d
    n = len(xs); den = [[1/(mu+x*e) for x in xs] for e in E2]
    r1 = COS*arb_mat(den); r2 = COS*arb_mat([[z*z for z in row] for row in den]); out = []
    e1 = [arb(0, float((tail*E**d[0]*2/mu).upper())) for d in DIST]; e2 = [arb(0, float((tail*E**d[0]*4/mu**2).upper())) for d in DIST]
    for j in range(n): out.append(([r1[i, j]+e1[i] for i in range(len(DIST))], [r2[i, j]+e2[i] for i in range(len(DIST))]))
    return out

def geometry(C):
    n = len(C); T = [[None]*n for _ in C]; A = [[0]*n for _ in C]; B = [[0]*n for _ in C]; two = {(0, 0): 4, (1, 1): 2, (2, 0): 1}
    for i, a in enumerate(C):
        for j, b in enumerate(C):
            p, q = abs(a[0]-b[0]), abs(a[1]-b[1]); d = (max(p, q), min(p, q)); T[i][j] = DIX[d]; A[i][j] = int(p+q == 1); B[i][j] = two.get(d, 0)
    return T, arb_mat(A), arb_mat(B)
def table(T, r): n = len(T); return arb_mat(n, n, [r[T[i][j]] for i in range(n) for j in range(n)])
def eye(n): return arb_mat(n, n, [int(i == j) for i in range(n) for j in range(n)])
def positive(M):
    """True only if the symmetric matrix M is certainly positive definite (pivots in ball arithmetic)"""
    n = M.nrows(); W = [[M[i, j] for j in range(n)] for i in range(n)]
    for k in range(n):
        if not W[k][k] > 0: return False
        for i in range(k+1, n):
            f = W[i][k]/W[k][k]
            for j in range(k+1, i+1): W[i][j] = W[i][j]-f*W[j][k]
        for i in range(k+1, n):
            for j in range(i+1, n): W[i][j] = W[j][i]
    return True

# ---------- Gauss quadrature of the second kind for int_0^pi sin^2(t) T((1+cos t)/2) dt with an error bound from an ellipse ----------
_nodes = {}
def nodes(n):
    if n not in _nodes: _nodes[n] = [((1+(PI*k/(n+1)).cos())/2, (PI*k/(n+1)).sin()**2) for k in range(1, n+1)]
    return _nodes[n]
def quad_error(n, size, beta, xmax):
    """2 M rho^-(2n-1)/(rho-1), M = bound of |T| on the ellipse rho; N in [-beta, nmax] is the selfadjoint operator of the resolvent"""
    nmax = 16*xmax+8*xmax.sqrt(); best = None
    for i in range(1, 60):
        rho = arb(1)+arb(i)/20; a = (rho+1/rho)/2; m1 = 1-beta*(1+a)/2; m3 = 1-nmax*(a-1)/2; m2 = 1-16*xmax*(a-1)/2
        if not (m1 > 0 and m3 > 0 and m2 > 0): break
        m = m1 if float(m1.lower()) < float(m3.lower()) else m3; m = arb(m.lower()); e = 2*size*16/m/m2**2*rho**(-(2*n-1))/(rho-1)
        if best is None or float(e.upper()) < float(best.upper()): best = e
    return best
BETAS = [fmpq(k, 100) for k in (40, 50, 60, 70, 80, 88, 94, 97)]+[fmpq(k, 1000) for k in (985, 992, 996, 998, 999)]
class Cell:
    def __init__(s, U1, U2):
        s.U1, s.U2 = U1, U2; s.xmin, s.xmax = arb(4)/(arb(U2)*arb(U2)), arb(4)/(arb(U1)*arb(U1)); s.kb = {}; s.tab = {}
    def tables(s, n, x, key):
        if (n, key) not in s.tab: s.tab[(n, key)] = kernels(arb(1), [z*x for z, _ in nodes(n)])
        return s.tab[(n, key)]
    def kbeta(s, b, x, key):
        if (b, key) not in s.kb: s.kb[(b, key)] = kernels(arb(b), [x])[0]
        return s.kb[(b, key)]
    def rule(s, size, test):
        """smallest beta for which the test proves N >= -beta; then a number of nodes with a small error bound"""
        for b in BETAS:
            if test(b): break
        else: raise ArithmeticError('no beta')
        for n in (10, 14, 20, 28, 40, 60, 90, 140, 220, 320):
            e = quad_error(n, size, arb(b), s.xmax)
            if float(e.upper()) < 1e-8: return n, e
        raise ArithmeticError('no quadrature')
    def lower(s, C):
        """D(C) at every U of the cell is >= the returned number"""
        T, A, B = geometry(C); n = len(C); I = eye(n)
        q, err = s.rule(n, lambda b: positive(I*arb(b)+B*s.xmax-A*table(T, s.kbeta(b, s.xmax, 'x')[0])*A*(4*s.xmin))); S = arb(0)
        for (z, w), (r1, r2) in zip(nodes(q), s.tables(q, s.xmax, 'x')):
            Z = (I+B*(z*s.xmax)-A*table(T, r1)*A*(4*s.xmin*z*z)).solve(A*table(T, r2)*A); S += w*sum((Z[i, i] for i in range(n)), arb(0))
        return (S/(q+1)-err)/s.U2
    def upper(s, C):
        """Delta(chessboard with the patch C) at every U of the cell is <= the returned number"""
        T, A, B = geometry(C); n = len(C)
        def test(b): g = table(T, s.kbeta(b, s.xmin, 'n')[0]); return positive(g-g*A*g*(2*s.xmax.sqrt()))
        q, err = s.rule(n, test); S = arb(0)
        for (z, w), (r1, r2) in zip(nodes(q), s.tables(q, s.xmin, 'n')):
            R = table(T, r1); Z = (R.inv()-A*R*A*(4*s.xmax*z*z)).solve(A*table(T, r2)*A); S += w*sum((Z[i, i] for i in range(n)), arb(0))
        return (S/(q+1)+err)/s.U1

# ---------- two highest filled levels of a patch ----------
_LF = 40; _kf = 2*np.pi*np.arange(_LF)/_LF; _ef = (2*np.cos(_kf)[:, None]+2*np.cos(_kf)[None, :])**2
def levels(C, U, kmax=2, slack=1e-7):
    """exact rationals l1, l2, .. with l_k <= lk for k <= kmax for the patch C at U, proved with trial vectors"""
    P = np.array(C); dx = (P[:, None, 0]-P[None, :, 0]) % _LF; dy = (P[:, None, 1]-P[None, :, 1]) % _LF; d1 = np.minimum(dx, _LF-dx)+np.minimum(dy, _LF-dy); Af = (d1 == 1)*1.
    Uf = float(U); x = 4/Uf**2; out = []; T, A, _ = geometry(C); n = len(C)
    assert positive(eye(n)*(arb(U)/2)-A)      # the levels on the light sites are all negative
    def form(l): g = np.real(np.fft.ifft2(1/(1-x*l*l+x*_ef)))[dx, dy]; return g+4/Uf*g@Af@g
    for k in range(1, kmax+1):
        lo, hi = Uf/2-np.linalg.eigvalsh(Af)[-1]-1e-9, Uf/2-1e-6
        for _ in range(50):
            m = (lo+hi)/2
            if np.linalg.eigvalsh(form(m))[k-1] < 0: hi = m
            else: lo = m
        l = fmpq(math.ceil((hi+slack)*1e9), 10**9); V = np.linalg.eigh(form(float(l.p)/float(l.q)))[1][:, :k]; V = arb_mat([[float(z) for z in row] for row in V])
        X = arb(4)/(arb(U)*arb(U)); gam = 1-X*arb(l)**2; assert gam > 0 and arb(l) < arb(U)/2
        g = table(T, kernels(gam, [X])[0][0]); Q = g+g*A*g*(4/arb(U)); assert positive(V.transpose()*Q*V*(-1)); out.append(l)
    return out

# ---------- constant c with Delta >= c * (number of bad bonds) ----------
WD = [(1, fmpq(4)), (2, fmpq(5)), (2, fmpq(6)), (3, fmpq(22, 3)), (4, fmpq(9))]
_gx, _gw = np.polynomial.legendre.leggauss(60); _th = (_gx+1)*np.pi/2; _sf = (1+np.cos(_th))/2; _wf = _gw*np.pi/2*np.sin(_th)**2
def density(z, d, om, xmin, xmax, xc, p0, p1, p2, om_num):
    a = 1+z*xc*p0; b = 1+z*xc*p2-4*p1*xc*z*z/(1+16*xc*z)      # z(w) = s^2/(a b), s = 1/(1+v^2)
    return 2*(2*a-1-xmax*om_num*z)/(a*a*a*b)-(1+xmax*om_num*z-4*xmin*(2*d-1)*z*z/(1+16*xmin*z))/(a*a*b*b)
def constant(U1, U2, xmin, xmax):
    f1, f2 = 4/float(U2)**2, 4/float(U1)**2; fc = (f1+f2)/2
    F = lambda p: -min((_wf*density(_sf, d, 0, f1, f2, fc, abs(p[0]), abs(p[1]), abs(p[2]), float(om.p)/float(om.q))).sum() for d, om in WD)
    x, h = [7., 5., 7.], 2.; v = F(x)                         # pattern search for three trial numbers; any positive values are allowed
    while h > 2e-3:
        for i, t in [(i, t) for i in range(3) for t in (h, -h)]:
            y = list(x); y[i] = max(y[i]+t, .01); w = F(y) if (1+16*fc)*(1+fc*y[2]) > 4.01*y[1]*fc else 9.
            if w < v: x, v = y, w; break
        else: h /= 2
    p = [arb(fmpq(round(abs(t)*10**4), 10**4)) for t in x]; xc = (xmin+xmax)/2; vals = []
    assert (1+16*xc)*(1+xc*p[2])-4*p[1]*xc > 0    # (1+16 xc z)(1+xc p2 z) - 4 p1 xc z^2 is 1 at z = 0; positive or concave on [0,1]: so a, b > 0 and z(w) > 0
    for d, om in WD:
        o = arb(om)
        def f(t, an): z = (1+t.cos())/2; return t.sin()**2*density(z, d, 0, xmin, xmax, xc, p[0], p[1], p[2], o)
        I = acb.integral(f, 0, acb(PI), rel_tol=arb(2)**-36, abs_tol=arb(2)**-36); vals.append(I.real)
    return min((v/(PI*U2)*2 for v in vals), key=lambda v: float(v.lower()))      # c = 2 min F(d)/d; 8/(pi U) * (1/8) int

# ---------- geometry of clusters ----------
N4 = ((1, 0), (-1, 0), (0, 1), (0, -1))
def star(cells): return sorted({(x+i, y+j) for x, y in cells for i, j in N4+((0, 0),)})
def tilt(p, q): return [(i+j, i-j) for i in range(p) for j in range(q)]
SHAPES = {'2x1': tilt(2, 1), '3x1': tilt(3, 1), '2x2': tilt(2, 2), '3x2': tilt(3, 2), '4x2': tilt(4, 2), '5x2': tilt(5, 2), '3x3': tilt(3, 3), '4x3': tilt(4, 3), '5x3': tilt(5, 3)}
def canon(C):
    best = None
    for sx in (1, -1):
        for sy in (1, -1):
            for sw in (1, -1):
                R = [(sx*x, sy*y)[::sw] for x, y in C]; mx = min(p[0] for p in R); my = min(p[1] for p in R); k = tuple(sorted((p[0]-mx, p[1]-my) for p in R)); best = k if best is None or k < best else best
    return best
def plaquettes(C):
    """(half the number of plaquettes with an odd number of known bad bonds, rounded up; True if there are none)"""
    S = set(C); H = {(x+i, y+j) for x, y in C for i, j in N4}-S; bad = lambda a, b: (a in S and b in S) or (a in H and b in H); X = S | H; odd = 0
    for x, y in {(x+a, y+b) for x, y in X for a in (0, -1) for b in (0, -1)}:
        q = [(x, y), (x+1, y), (x+1, y+1), (x, y+1)]; odd += sum(bad(q[i], q[(i+1) % 4]) for i in range(4)) % 2
    return (odd+1)//2, odd == 0
def theta(C, U2, r12, a12, lam12):
    """exact rational th with l_1 >= U/2 - th for all U <= U2, if C is the light cluster with the largest eigenvalue, the other light ones are <= r12, the heavy ones <= a12 (units 1e-12)"""
    S = set(C); H = sorted({(x+i, y+j) for x, y in C for i, j in N4}-S); R = sorted({(x+i, y+j) for x, y in H for i, j in N4}-S-set(H)); adj = lambda P, Q: [[int(abs(a[0]-b[0])+abs(a[1]-b[1]) == 1) for b in Q] for a in P]
    A, B, Br = adj(C, C), adj(C, H), adj(R, H); Af, Bf, Bs = np.array(A, float), np.array(B, float), np.array(Br, float); BB = Bs.T@Bs; I = np.eye(len(H)); U, r, a = float(U2), r12/UNIT, a12/UNIT; lo, hi = r+1e-6, lam12/UNIT
    if hi <= lo: return fmpq(lam12, UNIT)
    for _ in range(45):
        m = (lo+hi)/2; k = 1/(U+a-m)
        if np.linalg.eigvalsh(Af-k*Bf@np.linalg.solve(I+k/(m-r)*BB, Bf.T))[-1] <= m: hi = m
        else: lo = m
    t = fmpq(math.ceil((hi+1e-8)*1e10), 10**10); th = arb(t)
    if t >= fmpq(lam12, UNIT): return fmpq(lam12, UNIT)
    k = 1/(arb(U2)+arb(fmpq(a12, UNIT))-th); g = th-arb(fmpq(r12, UNIT)); assert g > 0 and k > 0
    Bm, Bz = arb_mat(B), arb_mat(Br); N = eye(len(H))+Bz.transpose()*Bz*(k/g); Q = eye(len(C))*th-arb_mat(A)+Bm*N.solve(Bm.transpose())*k
    return t if positive(Q) else fmpq(lam12, UNIT)

def down(x): return math.floor(float((x*UNIT).lower())*(1-1e-15))-1      # largest safe integer in units 1e-12
def dec(q): return f'{float(q.p)/float(q.q):.4f}'.rstrip('0').rstrip('.')
def run(BIN, TAB, U1, U2, d0, opt, G, TL):
    cell = Cell(U1, U2); uf = float(U1.p)/float(U1.q)
    def guess(cells): C = star(cells); K = np.array(C); w = np.linalg.eigvalsh((np.abs(K[:, None]-K[None]).sum(2) == 1)*1.); return sum(1 for a in C for b in C if abs(a[0]-b[0])+abs(a[1]-b[1]) == 1)/2/uf-w[-1]-w[-2]
    tau, name = None, ''
    for nm in sorted(SHAPES, key=lambda s: guess(SHAPES[s]))[:2]:
        C = star(SHAPES[nm]); l1, l2 = levels(C, U1); t = (arb(U1)-arb(l1)-arb(l2)-cell.upper(C))/2
        if tau is None or float(t.lower()) > float(tau.lower()): tau, name = t, nm
    if opt == 'worse': tau = tau-arb(1)/20
    c = constant(U1, U2, cell.xmin, cell.xmax)
    if opt == 'noshape': c = c/2
    c12, t12 = down(c), down(tau); d12 = int(d0*UNIT); tq = t12-d12; head = f'[{dec(U1)},{dec(U2)}] c>={c12/UNIT:.7f} tau>={t12/UNIT:.7f} patch {name}'
    L = 2*math.ceil((2*uf+20)/2-1e-9)                         # smallest even L >= 2U+20 in this cell
    if tq+c12*(L-1) < 4*UNIT: return False, head+' TORUS TOO SMALL', 0, None
    if t12-d12+41*c12 < 4*UNIT and not any(a <= c12 and p+41*a >= G[40] and p+41*a <= tq+41*c12 for a, p in TL): return False, head+' TAIL NOT COVERED', 0, None
    fd, ff = tempfile.mkstemp(prefix='clusters_', dir=os.environ.get('OUT') or None); os.close(fd)
    r = subprocess.run([BIN+'/clusters', str(c12), str(tq), TAB+'/G.txt', ff], capture_output=True, text=True)
    if r.returncode or 'RESULT clusters OK' not in r.stdout: os.remove(ff); return False, head+' LIST: '+r.stdout.split('\n')[0], 0, None
    emax = int(r.stdout.split()[1])
    if emax+5 > L: os.remove(ff); return False, head+' TORUS TOO SMALL', 0, None
    cl = {}
    for l in open(ff): a = [int(z) for z in l.split()]; cl[canon([(a[i], a[i+1]) for i in range(4, len(a), 2)])] = a[:4]
    os.remove(ff); worst = None; ok = True
    for C, (e, f, o, lam) in sorted(cl.items(), key=lambda z: z[1]):
        o1, closed = plaquettes(C); D = None
        for j in range(max(o, o1), 200):
            m = e+f+j
            if m % 2 or (closed and j == 2): continue
            if lam <= tq+c12*m: break                          # E_1 - E_0 >= c m + U/2 - lambda(C)
            if D is None: D = down(cell.lower(C))
            th = fmpq(lam, UNIT) if opt == 'nopush' else theta(C, U2, G[j], G[f+j], lam); s = max(D, c12*m)+t12-math.ceil(float(th.p)/float(th.q)*UNIT*(1+1e-15)+1)
            if worst is None or s < worst[0]: worst = (s, len(C), e, f, j)
            if s < d12: ok = False
    return ok, head+f' largest bond number {emax} clusters {len(cl)}'+(f' smallest surplus {worst[0]/UNIT:.5f} (sites {worst[1]}, bonds {worst[2]}, f {worst[3]}, j {worst[4]})' if worst else ''), len(cl), worst
def main():
    BIN, TAB = sys.argv[1:3]; q = lambda s: fmpq(int(round(float(s)*10**6)), 10**6); U, UE, h, d0 = map(q, sys.argv[3:7]); opt = sys.argv[7] if len(sys.argv) > 7 else ''
    G = [0]+[int(l.split()[1]) for l in open(TAB+'/G.txt') if l[0].isdigit()]; assert len(G) == 41; TL = [tuple(map(int, l.split()[:2])) for l in open(TAB+'/T.txt') if l[0].isdigit()]
    G += [4*UNIT]*400; bad = cells = lists = 0; small = None; t0 = time.time(); a = U
    while a < UE:
        b = min(a+h, UE); t1 = time.time(); ok, text, k, w = run(BIN, TAB, a, b, d0, opt, G, TL); cells += 1; bad += not ok; lists += k; print(text, 'OK' if ok else 'FAIL', f'{time.time()-t1:.1f} s', flush=True)
        if w and (small is None or w[0] < small): small = w[0]
        a = b
    print(f'RESULT certificate [{dec(U)},{dec(UE)}] cells {cells} clusters {lists} smallest surplus of a listed cluster {small/UNIT if small else None} time {time.time()-t0:.0f} s; 2E1-E2-E0 >= {dec(2*d0)}: failures {bad} {"OK" if not bad else "FAIL"}'); sys.exit(1 if bad else 0)
if __name__ == '__main__': main()
