"""Program 2 for long waves: written separately from program 1. Trial and test fields are built as polynomials in t = r^2 (coefficient space, arb balls with
many bits); no contiguity relations and no closed matrix entries are used. Everything is real in the coordinates (a, w = i*what). Positivity: floating-point
Cholesky with an a-priori rounding bound; A-interval by cells with a norm bound of the Taylor remainder; tail constant from -div((1-r^2) grad).
usage: python long2.py l01 [l02 ...]     reads certificates_long/, writes logs/long2_l01.jsonl"""
import sys, os, json, math, hashlib
from fractions import Fraction as Fr
import numpy as np
from flint import fmpq, fmpz, arb, arb_mat, ctx
HERE = os.path.dirname(os.path.abspath(__file__)); U = 2.0**-53; BW = 6; SHEAR = 1.
def T_(X): return X.transpose()
def jac(j, m): return [(-1)**(j-s)*math.comb(j, s)*math.comb(j+m+s, j) for s in range(j+1)]          # P_j^(0,m)(2t-1)
def poly(m, J):                             # P_j - P_{j+1}, j < J (integer coefficients)
    P = [jac(j, m) for j in range(J+1)]; return [[(x if i < j+1 else 0)-y for i, (x, y) in enumerate(zip(P[j]+[0], P[j+1]))] for j in range(J)]
def cm(cols, N): return arb_mat([[arb(c[a]) if a < len(c) else arb(0) for c in cols] for a in range(N)])
def shift(X, s=1): N, C = X.nrows(), X.ncols(); return arb_mat([[X[a-s, j] if a >= s else arb(0) for j in range(C)] for a in range(N)])   # times t^s
def diagm(v): N = len(v); return arb_mat([[v[i] if i == j else arb(0) for j in range(N)] for i in range(N)])
class Fld:                                  # field (p, U, W): u_+ = r^(n+1) p, u_- = r^(n-1) U, w = r^n W (n >= 1);  (None, U, W): u_r = r U, w = W (n = 0)
    def __init__(s, p, u, w): s.c = (p, u, w)
def grams(ms, N):                           # weights of the three components: L2, Dirichlet, advection (1-r^2)
    out = []
    for m, w in ms:
        G0 = arb_mat([[arb(w)/(2*(a+b+m+1)) for b in range(N)] for a in range(N)]); G1 = arb_mat([[arb(w)/(2*(a+b+m+1))-arb(w)/(2*(a+b+m+2)) for b in range(N)] for a in range(N)])
        Dg = arb_mat([[arb(w)*((m+2*a)*(m+2*b)+m*m)/(2*(a+b+m)) if a+b+m > 0 else arb(0) for b in range(N)] for a in range(N)]); out.append((G0, Dg, G1))
    return out
def forms(n, Q):
    N = Q+8; ctx.prec = int(6.2*N)+260; hf = arb(1)/2
    if n:
        ep, ew = poly(n+1, Q), poly(n, Q); Z = cm([[]]*Q, N); sa = diagm([(arb(2)/(2*(2*j+n+3))).sqrt() for j in range(Q)]); sw = diagm([(arb(1)/(2*(2*j+n+2))).sqrt() for j in range(Q)])
        def hc(X, Y): return arb_mat([[X[i, j] for j in range(Q)]+[Y[i, j] for j in range(Q)] for i in range(N)])
        P = cm(ep, N)*sa; W = cm(ew, N)*sw                                   # u_+ = sqrt2 e_j, w = e_j
        # divergence of a 2D field: t p' + (n+1) p + U' = 0, U(1) = 0
        cols = []
        for c in ep:
            d = [fmpq(0)]+[fmpq(-(n+1+k)*x, k+1) for k, x in enumerate(c)]; d[0] = -sum(d[1:], fmpq(0)); cols.append(d)
        U0 = cm(cols, N)*sa; one = arb(1)/n
        L = lambda x: (x*one, shift(x)*(-one))                               # L(i x r^n): u_+ = r^(n+1) x/n, u_- = -r^(n-1) t x/n
        Ls = lambda p, u: (shift(p)-u)*(one/2)                                # L* u = i r^n (t p - U)/(2n)
        lp, lu = L(W); a = (hc(P, Z), hc(U0, Z)); lw = (hc(Z, lp), hc(Z, lu)); w = hc(Z, W); up, um = a[0]+lw[0], a[1]+lw[1]; Lu = Ls(up, um)
        chi = {'a': [shift(w)*(one*one)-Lu, shift(Lu)*(one*one)], 'g': [w, Lu]}; O = w*0                       # chi' = -L*u + (g+r^2/n^2)(w+A L*u)
        def fld(c, v): x = [L(z) for z in c]; F = [Fld(a[0] if v else O, a[1] if v else O, c[0])]+[Fld(x[i][0], x[i][1], c[i+1] if i+1 < len(c) else O) for i in range(len(c))]; return F
        tests = {'a': fld(chi['a'], True), 'g': fld(chi['g'], False), 'M': [Fld(a[0], a[1], w), Fld(lw[0], lw[1], O)]}; trial = Fld(up, um, w); ms = [(n+1, hf), (n-1, hf), (n, 1)]
        lift = (shift(up)+um)*hf; mw = n                                      # r u_r = r^n (t p + U)/2
    else:
        ew = poly(0, Q+1)[1:]; sw = diagm([(arb(1)/(2*(2*j+4))).sqrt() for j in range(Q)]); W = cm(ew, N)*sw; cols = []
        for c in ew: cols.append([fmpq(x, 2*(k+1)) for k, x in enumerate(c)]); assert sum(cols[-1], fmpq(0)) == 0
        Uq = cm(cols, N)*sw; O = W*0; trial = Fld(O, Uq, W)                    # w = i W: (1/r)(r u_r)' = -i w = W, u_r = r U
        tests = {'M': [Fld(O, O, W), Fld(O, Uq, O)]}; ms = [(1, 0), (1, 1), (0, 1)]; lift = shift(Uq); mw = 0
    G = grams(ms, N); y = trial.c; GL, GD, GA = [[G[c][e]*y[c] for c in range(3)] for e in range(3)]; Gl = G[2][0]*lift*(-2)*arb(SHEAR); res = {}
    ip = lambda F, Y: sum((T_(F.c[c])*Y[c] for c in range(1, 3)), T_(F.c[0])*Y[0])
    for nm, F in tests.items():
        d = len(F); M = [ip(f, GL) for f in F]; D = [ip(f, GD) for f in F]; C = [ip(f, GA) for f in F]; Lf = [T_(f.c[2])*Gl for f in F]
        # -2 k r u_r: <chi, r u_r> with chi = i chihat and r u_r real gives the factor -i
        res[nm] = dict(M=M, K0=[D[0]]+[D[i]+M[i-1] for i in range(1, d)]+[M[-1]], C=C, L=Lf)
    return res
class MR:                                   # midpoint-radius matrices
    def __init__(s, m, r): s.m = m; s.r = r
    def __add__(s, o): m = s.m+o.m; return MR(m, (s.r+o.r)*(1+1e-12)+4*U*np.abs(m))
    def __matmul__(s, o): a, b = np.abs(s.m), np.abs(o.m); g = 8*(s.m.shape[1]+4)*U; return MR(s.m@o.m, (a@o.r+s.r@(b+o.r)+g*(a@b))*(1+1e-9))
    def scale(s, x): return MR(s.m*x, (s.r*abs(x))*(1+1e-12)+8*U*np.abs(s.m*x))
    def herm(s): m = (s.m+s.m.conj().T)/2; return MR(m, (s.r+s.r.T)/2*(1+1e-12)+4*U*np.abs(m))
    def sub(s, ix): return MR(s.m[ix], s.r[ix])
    def cong(s, d): return MR(s.m*d[:, None]*d, s.r*d[:, None]*d)
def tofl(re, im):                           # arb matrices -> MR; radius = conversion error + ball radius
    Z0 = im if re is None else re; R, C = Z0.nrows(), Z0.ncols(); m = np.zeros((R, C), complex); r = np.zeros((R, C))
    for X, f in ((re, 1), (im, 1j)):
        if X is None: continue
        x = np.array([[float(X[i, j].mid()) for j in range(C)] for i in range(R)]); e = np.array([[float(X[i, j].rad()) for j in range(C)] for i in range(R)])
        assert e.max() < 1e-20, 'precision'; m += f*x; r += np.abs(x)*4*U+e*(1+1e-10)+1e-300
    return MR(m, r)
_F = {}
def getf(n, Q):
    if n not in _F or _F[n][1] < Q:
        _F.clear(); R = forms(n, Q); out = {}
        for nm, d in R.items():
            out[nm] = dict(M=[tofl(X, None) for X in d['M']], K0=[tofl(X, None) for X in d['K0']], K1=[tofl(None, d['C'][i]+d['L'][i]*(-1)) for i in range(len(d['C']))])
            # K1 = i<W.,.> - 2<chi, r u_r>;  chi = i chihat, conj gives -i:  -2*(-i)<chihat, r u_r> = +2i<..>, and L holds -2<chihat, r u_r>
            fam = 2 if n else 1; q = Q
            for L in out[nm].values():
                for X in L:
                    i, j = np.indices(X.m.shape); far = np.abs(i % q-j % q) > BW; assert np.abs(X.m[far]).max(initial=0) < 1e-18; X.m[far] = 0; X.r[far] = 0   # exact zeros (band lemma)
        _F[n] = (out, Q); ctx.prec = 53
    return _F[n]
def norm2(X): A = np.abs(X.m)+X.r; return min(math.sqrt(A.sum(0).max()*A.sum(1).max()), math.sqrt((A*A).sum()))*(1+1e-9)
def pd(X, rho=0.):                          # X - rho > 0 (Rump 2006)
    n = len(X.m); A = (X.m+X.m.conj().T)/2; np.fill_diagonal(A, A.diagonal().real); tr = np.abs(A.diagonal()).sum(); d = (rho+X.r.sum(1).max()+4*U*np.abs(A).max()+16*(n+4)*U*tr)*(1+1e-9)
    if not np.isfinite(d) or not np.isfinite(A).all(): return False
    try: np.linalg.cholesky(A-d*np.eye(n)); return True
    except np.linalg.LinAlgError: return False
def bl(m, j): return 1/math.sqrt((2*j+m)*(2*j+m+2)-m*m)          # |f| <= bl |grad f| if the first j Zernike coefficients of f vanish
def tail(n, q, k, A, g):                    # floating point, final factor 1-1e-9 covers rounding
    k = k*abs(SHEAR)*(1+1e-12)
    if n == 0: return (1-2*k*bl(0, q+1)**2*bl(1, q)*(1+1e-12))*(1-1e-9)
    bd = max(bl(n+1, q-2), bl(n-1, q-1)); bm = bl(n, q-1); bp = bl(n, q); rg = math.sqrt(g); a = A/n**2; c0 = (1+A*(g+1/n**2))*bm/(n*rg); tt = []
    for x, y, ka in ((k*bd*bd/n, 0., c0+k*rg*bm*bd), (2*k*bp*bd*bd*(1+a), 2*k*bp*a*bm*bm, c0+k*bp*bd*a*bm/(n*rg)+k*rg*n*bp*bm*bd*(1+a))): tt.append(1-(x+y)/2-math.hypot((x-y)/2, ka))
    lam = math.sqrt(1+1/(n-1)) if n > 1 else 1.; k1 = A*lam/n**2; s = 1/(n*rg); return (max(tt)-1e-12)/(1+k1*(1+max(s, 1/s)))**2*(1-1e-9)
def check(n, box, p, q, l, g, F, maxcells=200, info=None):
    A1, A2, k1, k2 = [Fr(x) for x in box]; gf = float(Fr(g)); assert Fr(gf) == Fr(g)
    if not (0 <= A1 <= A2 and 0 <= k1 <= k2 and gf > 0 and p >= 1 and l >= 1 and q >= p+BW and q >= 4): return False, 'format', 0
    Q = q+l; f, S = getf(n, Q+2*BW); fam = 2 if n else 1; F = np.asarray(F, complex); F = (F+F.conj().T)/2
    if F.shape != (fam*p,)*2 or not np.isfinite(F).all(): return False, 'F', 0
    if n: ph = np.r_[np.ones(p), -1j*np.ones(p)]; F = ph[:, None]*F*ph.conj()         # coordinates what = -i w (exact)
    up = 1+1e-12; aA, ak = float(A2)*up, float(k2)*up; t = tail(n, q, ak, aA, gf)
    if not t > 0: return False, 'tail', 0
    ne = 4; zero = lambda: MR(np.zeros((fam*S,)*2, complex), np.zeros((fam*S,)*2)); parts = {}
    for key in ('K0', 'K1'):
        L = [zero() for _ in range(ne)]
        for nm, s in ((('a', 1.), ('g', gf)) if n else (('M', 1.),)):
            for e, X in enumerate(f[nm][key]): L[e] = L[e]+X.scale(s)
        parts[key] = [X.herm() for X in L]
    d = np.sqrt(np.r_[2*np.ones(S), gf*np.ones(S)]) if n else np.ones(S); jj = np.arange(fam*S) % S; phi = np.clip(jj-q, 0, l)*(math.pi/2/l)
    ab = lambda X: np.abs(X.m)+X.r; Tb = sum(aA**e*(ab(parts['K0'][e])+ak*ab(parts['K1'][e])) for e in range(ne))
    eps = 0.5*(Tb*(phi[:, None]-phi)**2/np.outer(d, d)).sum(1)*(1+1e-9)
    if not eps[jj < Q+BW].max() < t: return False, 'localisation %.3g tail %.3g' % (eps[jj < Q+BW].max(), t), 0
    ix = np.concatenate([c*S+np.arange(Q) for c in range(fam)]); ip = np.concatenate([c*S+np.arange(p) for c in range(fam)]); e1 = eps[ix]; e1 = np.where(e1 > 0, e1*d[ix]**2*(1+1e-9), 0.)
    Fm = MR(F, 0*np.abs(F)); M = [X.sub(np.ix_(ip, ix)) for X in f['M']['M']]; Mt = [MR(X.m.conj().T, X.r.T) for X in M]; cells = 0
    for k in sorted({k1, k2}):
        kf = float(k); C = [parts['K0'][e].sub(np.ix_(ix, ix))+parts['K1'][e].sub(np.ix_(ix, ix)).scale(kf) for e in range(ne)]; K = [X.sub(np.ix_(ip, ix)) for X in f['M']['K0']]
        for e, X in enumerate(f['M']['K1']): K[e] = K[e]+X.sub(np.ix_(ip, ix)).scale(kf)
        FK = [Fm@X for X in K]
        for i in range(2):
            for j in range(3): C[i+j] = C[i+j]+(Mt[i]@FK[j]).herm()
        C[0] = MR(C[0].m-np.diag(e1), C[0].r+np.diag(4*U*(e1+np.abs(C[0].m.diagonal())))); nc = len(C); st = [(A1, A2)]
        while st:
            lo, hi = st.pop(); cells += 1
            if cells > maxcells: return False, 'cells', cells
            c = float((lo+hi)/2); h = float((hi-lo)/2)*(1+1e-12)+4*U*abs(c); D = []
            for i in range(nc):
                X = C[i]
                for j in range(i+1, nc): X = X+C[j].scale(math.comb(j, i)*c**(j-i))
                D.append(X)
            s = 2.0**np.round(-0.5*np.log2(np.maximum(D[0].m.diagonal().real, 1e-6))); D = [X.cong(s) for X in D]; rho = sum(h**i*norm2(D[i]) for i in range(2, nc))*(1+1e-9)
            if h == 0 or lo == hi:
                if pd(D[0]+D[1].scale(h), rho): continue
                return False, 'E', cells
            if pd(D[0]+D[1].scale(h), rho) and pd(D[0]+D[1].scale(-h), rho): continue
            if not pd(D[0]): return False, 'E at A=%.4g k=%s least eigenvalue %.3g' % (c, k, np.linalg.eigvalsh(D[0].m)[0]), cells
            mid = (lo+hi)/2; st += [(lo, mid), (mid, hi)]
    return True, 'ok', cells
def analytic(n, k, A, gamma):               # large n: valid for n and all larger n with g = gamma/n^2
    if n == 0: return 1-2*k*bl(0, 1)**2/math.sqrt(3) > 1e-9                            # |u_r|^2 <= |grad u_r|^2/3 for index 1
    if n == 1: return False
    bd, bm = 1/math.sqrt((n-1)**2+5.76), 1/math.sqrt(n*n+5.76)       # |grad f|^2 >= (m^2+j_{0,1}^2)|f|^2, j_{0,1} = 2.404...
    return 1-k*bd*bd/n > (((1+A*(gamma+1)/n**2)*bm/math.sqrt(gamma)+k*math.sqrt(gamma)*bd*bm/n)**2)*(1+1e-9)+1e-9
def unpack(G):                              # inverse of the packing: F_ij = G_ij + i G_ji for i > j, F_ii = G_ii
    N = len(G); F = np.zeros((N, N), complex)
    for i in range(N):
        F[i, i] = float(G[i, i])
        for j in range(i): F[i, j] = complex(float(G[i, j]), float(G[j, i])); F[j, i] = F[i, j].conjugate()
    return F
if __name__ == "__main__":
    os.makedirs(HERE+'/logs', exist_ok=True)
    for s in sys.argv[1:]:
        D = np.load(f'{HERE}/certificates_long/{s}.npy', mmap_mode='r'); cnt = bad = 0; out = open(f'{HERE}/logs/long2_{s}.jsonl', 'w')
        for c in map(json.loads, open(f'{HERE}/certificates_long/{s}.jsonl')):
            N = c['N']; G = np.array(D[c['at']:c['at']+N*N]); r = check(c['n'], c['box'], c['p'], c['q'], c['l'], c['g'], unpack(G.reshape(N, N))); cnt += 1; bad += not r[0]
            out.write(json.dumps(dict(id=c['id'], n=c['n'], box=c['box'], F=hashlib.sha256(G.tobytes()).hexdigest()[:24], ok=bool(r[0]), info=r[1]))+'\n'); out.flush()
        print('RESULT long waves, program 2', s, cnt, 'certificates', bad, 'refused', flush=True)
