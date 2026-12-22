"""Program 2: exact rational forms, floating point with a-priori error bounds. Written separately from program 1; no common code.

Differences from program 1: the forms are computed from integrals of the velocity polynomials with rational coefficients (u- is found by
integrating the divergence equation, no Zernike identities); the tail constant comes from a different inequality; positivity is proved by a
floating-point Cholesky factorisation with an a-priori rounding bound; the alpha-interval is cut into cells and the Taylor remainder of
order 2 to 6 is bounded in norm; V > 0 is proved at one alpha only and extended by continuity (Lemma 8 of the paper).

usage: python program2.py strip [strip ...]     (reads certificates/, writes logs/p2_<strip>.jsonl)"""
import sys, os, json, time, math, hashlib
from fractions import Fraction as Fr
import numpy as np
from flint import fmpq, fmpq_mat, arb, ctx
ctx.prec = 200; U = 2.0**-53
HERE = os.path.dirname(os.path.abspath(__file__))
SHEAR = Fr(1)                 # changed only by the controls
q0 = fmpq(0)

# ---- exact forms ---------------------------------------------------------------------------------------------------------------
def T_(X): return X.transpose()
def jac(j, m):                # coefficients in t = r^2 of the Jacobi polynomial P_j^(0,m)(2t-1)
    return [fmpq((-1)**(j-s)*math.comb(j, s)*math.comb(j+m+s, j)) for s in range(j+1)]
def gram(s, N):               # int_0^1 t^(a+b+s-1) dt / 2 = int_0^1 r^(2a+2b+2s-1) dr
    return fmpq_mat([[fmpq(1, 2*(a+b+s)) if a+b+s > 0 else q0 for b in range(N)] for a in range(N)])
def coef(cols, N): return fmpq_mat([[c[a] if a < len(c) else q0 for c in cols] for a in range(N)])
def basis(m, J):              # r^m (P_j - P_{j+1}), squared Dirichlet norm 2(2j+m+2)
    return [[x-y for x, y in zip(jac(j, m)+[q0], jac(j+1, m))] for j in range(J)]
def integ1(c):                # int_1^t
    d = [q0]+[c[k]/(k+1) for k in range(len(c))]; d[0] = -sum(d[1:], q0); return d
def dirichlet(C1, C2, m, N):
    def D(C): return fmpq_mat([[C[a, j]*(m+2*a) for j in range(C.ncols())] for a in range(N)])
    X = T_(D(C1))*gram(m, N)*D(C2)
    return X if m == 0 else X+T_(C1)*gram(m, N)*C2*fmpq(m*m)
def forms(n, Q, rot=0):
    """coefficients of the powers of alpha, as (real part, imaginary part), of M, K0 (no Re), K1 (factor Re); squares of the scalings"""
    N = Q+3; z = [q0]; h = fmpq(1, 2); g = fmpq(SHEAR.numerator, SHEAR.denominator)
    if n >= 1:
        ep, ew = basis(n+1, Q), basis(n, Q); P = coef(ep+[z]*Q, N); W = coef([z]*Q+ew, N)
        u0 = [integ1([-(n+1+k)*c[k] for k in range(len(c))]) for c in ep]; u1 = [integ1([-x for x in w]) for w in ew]
        U0 = coef(u0+[z]*Q, N); U1 = coef([z]*Q+u1, N)          # u- = r^(n-1) (U0 + i alpha U1), vanishing at r = 1
        nsq = [fmpq(2)/(2*(2*j+n+3)) for j in range(Q)]+[fmpq(1)/(2*(2*j+n+2)) for j in range(Q)]
        def bil(f):           # 1/2 u+ u+ + 1/2 u- u- + w w
            a0 = (f(P, P, n+1)+f(U0, U0, n-1))*h+f(W, W, n); a1 = (f(U0, U1, n-1)-f(U1, U0, n-1))*h; Z = a0*q0
            return [(a0, Z), (Z, a1), (f(U1, U1, n-1)*h, Z)]
        lift = [(-(T_(W)*gram(n+2, N)*P+T_(W)*gram(n+1, N)*U0)*g, None), (None, -(T_(W)*gram(n+1, N)*U1)*g)]; fam = 2
    else:
        ew = basis(0, Q+1)[1:]; W = coef(ew, N); u1 = []
        for w in ew:          # r u_r = -(i alpha/2) int_0^t w
            I = [w[k]/(k+1) for k in range(len(w))]; assert sum(I, q0) == 0; u1.append([-x*h for x in I])
        U1 = coef(u1, N); nsq = [fmpq(1)/(2*(2*j+4)) for j in range(Q)]
        def bil(f): a0 = f(W, W, 0); Z = a0*q0; return [(a0, Z), (Z, Z), (f(U1, U1, 1), Z)]
        lift = [(None, None), (None, -(T_(W)*gram(2, N)*U1)*fmpq(2)*g)]; fam = 1
    M = bil(lambda X, Y, m: T_(X)*gram(m+1, N)*Y); D = bil(lambda X, Y, m: dirichlet(X, Y, m, N))
    C = bil(lambda X, Y, m: T_(X)*(gram(m+1, N)-gram(m+2, N))*Y); Z = M[0][0]*q0
    K0 = [[Z, Z] for _ in range(5)]; K1 = [[Z, Z] for _ in range(5)]
    for i in range(3):
        for c in (0, 1): K0[i][c] = K0[i][c]+D[i][c]; K0[i+2][c] = K0[i+2][c]+M[i][c]
        K1[i+1][0] = K1[i+1][0]-C[i][1]; K1[i+1][1] = K1[i+1][1]+C[i][0]                       # times i alpha
    if rot:                   # control flow: solid-body rotation, i rot on u+ and -i rot on u-
        def S(X, Y, m): return T_(X)*gram(m+1, N)*Y*(h*fmpq(Fr(rot).numerator, Fr(rot).denominator))
        K0[0][1] = K0[0][1]+S(P, P, n+1)-S(U0, U0, n-1); K0[1][0] = K0[1][0]+S(U0, U1, n-1)-S(U1, U0, n-1); K0[2][1] = K0[2][1]-S(U1, U1, n-1)
    for i in range(2):
        for c in (0, 1):
            if lift[i][c] is not None: K1[i][c] = K1[i][c]+lift[i][c]
    return M, K0, K1, nsq, fam
def channel_forms(Q):         # plane Poiseuille, w = sum c_j (L_{j+1}-L_{j+3}), u' = -i alpha w; for the controls only
    N = Q+8; h = fmpq(1, 2); L = [[fmpq(1)], [q0, fmpq(1)]]
    for k in range(1, Q+4):
        a = [q0]+[x*fmpq(2*k+1, k+1) for x in L[k]]; b = L[k-1]+[q0]*(len(a)-len(L[k-1])); L.append([x-y*fmpq(k, k+1) for x, y in zip(a, b)])
    ew = [[x-y for x, y in zip(L[j]+[q0]*2, L[j+2])] for j in range(1, Q+1)]; eu = []
    for w in ew:
        I = [q0]+[x/(k+1) for k, x in enumerate(w)]; I[0] = -sum((x*(-1)**k for k, x in enumerate(I)), q0); assert sum(I, q0) == 0; eu.append([-x for x in I])
    def col(V, s=0): return coef([[q0]*s+v for v in V], N)
    G = fmpq_mat([[fmpq(2, a+b+1) if (a+b) % 2 == 0 else q0 for b in range(N)] for a in range(N)])
    def ip(X, Y): return T_(X)*G*Y
    def d(V): return [[x*k for k, x in enumerate(v)][1:] for v in V]
    W, V, W1, V1 = col(ew), col(eu), col(ew, 1), col(eu, 1); M0, M2 = ip(W, W), ip(V, V); Z = M0*q0
    C0, C2 = M0-ip(W1, W1), M2-ip(V1, V1); lf = ip(W, V1)*fmpq(-2)*fmpq(SHEAR.numerator, SHEAR.denominator)
    M = [(M0, Z), (Z, Z), (M2, Z)]; K0 = [(ip(col(d(ew)), col(d(ew))), Z), (Z, Z), (ip(col(d(eu)), col(d(eu)))+M0, Z), (Z, Z), (M2, Z)]
    return M, K0, [(Z, Z), (Z, C0+lf), (Z, Z), (Z, C2), (Z, Z)], [fmpq(1, 2*(2*j+3)) for j in range(1, Q+1)], 1

# ---- floating point with error bounds --------------------------------------------------------------------------------------------
def tofloat(X, nsq):          # scaled entries; relative rounding error at most 2^-52 in each part
    s = [arb(x).sqrt() for x in nsq]; k = range(len(s))
    P = [np.array([[float((arb(Y[i, j])*s[i]*s[j]).mid()) if Y[i, j] != 0 else 0. for j in k] for i in k]) for Y in X]
    A = P[0]+1j*P[1]; return A, np.abs(A)*4*U
class MR:                     # midpoint-radius matrices; the radii include generous allowances for their own rounding
    def __init__(s, m, r): s.m = m; s.r = r
    def __add__(s, o): m = s.m+o.m; return MR(m, (s.r+o.r)*(1+1e-12)+4*U*np.abs(m))
    def __matmul__(s, o):
        k = s.m.shape[1]; a, b = np.abs(s.m), np.abs(o.m); g = 8*(k+4)*U
        return MR(s.m@o.m, (a@o.r+s.r@(b+o.r)+g*(a@b))*(1+1e-9))
    def scale(s, x): return MR(s.m*x, (s.r*abs(x))*(1+1e-12)+8*U*np.abs(s.m*x))     # x real, relative error of x at most 4U
    def herm(s): m = (s.m+s.m.conj().T)/2; return MR(m, (s.r+s.r.T)/2*(1+1e-12)+4*U*np.abs(m))
    def sub(s, ix): return MR(s.m[ix], s.r[ix])
    def cong(s, d): return MR(s.m*d[:, None]*d, s.r*d[:, None]*d)                   # d = powers of two: exact
def norm2(X): A = np.abs(X.m)+X.r; return min(math.sqrt(A.sum(0).max()*A.sum(1).max()), math.sqrt((A*A).sum()))*(1+1e-9)
def pd(X, rho=0.):            # proves X - rho I > 0: Cholesky of the shifted midpoint runs to the end, shift >= all errors (Rump 2006)
    n = len(X.m); A = (X.m+X.m.conj().T)/2; np.fill_diagonal(A, A.diagonal().real); tr = np.abs(A.diagonal()).sum()
    d = (rho+X.r.sum(1).max()+4*U*np.abs(A).max()+16*(n+4)*U*tr)*(1+1e-9)
    if not np.isfinite(d) or not np.isfinite(A).all(): return False
    try: np.linalg.cholesky(A-d*np.eye(n)); return True
    except np.linalg.LinAlgError: return False

_F = {}
def getforms(kind, n, Q, rot=0):
    key = (kind, n, Q, Fr(rot), SHEAR)
    if key not in _F:
        _F.clear(); M, K0, K1, nsq, fam = channel_forms(Q) if kind == 'channel' else forms(n, Q, rot)
        band = max([abs(i % Q-j % Q) for L in (M, K0, K1) for X in L for c in (0, 1) for i in range(fam*Q) for j in range(fam*Q) if X[c][i, j] != 0])
        assert band <= (6 if kind == 'channel' else 3), band
        _F[key] = tuple([MR(*tofloat(x, nsq)) for x in L] for L in (M, K0, K1))+(fam,)
    return _F[key]
def lam(kind, n, q):          # |f|^2 <= |grad f|^2/lam if f is orthogonal to the first q functions (operator -div((1-r^2) grad); Lemma 6)
    m = max(n-1, 0); return Fr(q*(q+1)) if kind == 'channel' else Fr((2*q+m)*(2*q+m+2)-m*m)
def check(kind, n, box, p, q, F, rot=0, maxcells=400):
    a1, a2, R1, R2 = [Fr(x) for x in box]
    if not (0 <= a1 <= a2 and 0 <= R1 <= R2 and p >= 1 and q >= p+4 and (kind == 'pipe') == (n >= 1)): return False, 'format', 0
    Q = q+4; M, K0, K1, fam = getforms(kind, n, Q, rot); F = np.asarray(F, dtype=complex)
    if F.shape != (fam*p, fam*p) or not np.isfinite(F).all(): return False, 'F', 0
    F = (F+F.conj().T)/2; Fm = MR(F, 0*np.abs(F)); full = np.arange(fam*Q)
    ip = np.concatenate([f*Q+np.arange(p) for f in range(fam)]); t = np.concatenate([f*Q+np.arange(q, Q) for f in range(fam)])
    am = float((a1+a2)/2); Mp = [X.sub(np.ix_(ip, ip)) for X in M]; Ma = Mp[0]+Mp[1].scale(am)+Mp[2].scale(am*am); V = (Ma+(Ma@(Fm@Ma))).herm()
    if not pd(V.cong(2.0**np.round(-0.5*np.log2(np.maximum(np.abs(V.m.diagonal()), 1e-300))))): return False, 'V', 0
    cells = 0
    for R in (R1, R2):
        tau = 1-abs(SHEAR)*R/lam(kind, n, q)
        if tau <= 0: return False, 'tail', 0
        K = [K0[i]+K1[i].scale(float(R)) for i in range(5)]; C = [MR(np.zeros((fam*Q,)*2, complex), np.zeros((fam*Q,)*2)) for _ in range(7)]
        FK = [Fm@X.sub(np.ix_(ip, full)) for X in K]
        for i in range(5): C[i] = C[i]+K[i]
        for i in range(3):
            Mi = M[i].sub(np.ix_(full, ip))
            for j in range(5): C[i+j] = C[i+j]+(Mi@FK[j])
        C = [X.herm() for X in C]
        for d in range(7): C[d].m[np.ix_(t, t)] = 0; C[d].r[np.ix_(t, t)] = 0
        C[0].m[t, t] = float(tau)*(1-1e-12); st = [(a1, a2)]
        while st:
            l, r = st.pop(); cells += 1
            if cells > maxcells: return False, 'cells', cells
            c = float((l+r)/2); h = float((r-l)/2)*(1+1e-12)+4*U*abs(c); D = []         # E(c+x) = sum_k x^k D_k, |x| <= h
            for k in range(7):
                X = C[k]
                for j in range(k+1, 7): X = X+C[j].scale(math.comb(j, k)*c**(j-k))
                D.append(X)
            s = 2.0**np.round(-0.5*np.log2(np.maximum(D[0].m.diagonal().real, 1e-3))); D = [X.cong(s) for X in D]
            rho = sum(h**k*norm2(D[k]) for k in range(2, 7))*(1+1e-9)
            if pd(D[0]+D[1].scale(h), rho) and pd(D[0]+D[1].scale(-h), rho): continue
            if not pd(D[0]): return False, 'E at alpha %.6g, Re %s' % (c, R), cells
            mid = (l+r)/2; st += [(l, mid), (mid, r)]
    return True, 'ok', cells

def hermitian(G):             # inverse of the packing: F_ij = G_ij + i G_ji for i > j, F_ii = G_ii
    N = len(G); F = np.zeros((N, N), complex)
    for i in range(N):
        F[i, i] = float(G[i, i])
        for j in range(i): F[i, j] = complex(float(G[i, j]), float(G[j, i])); F[j, i] = F[i, j].conjugate()
    return F
if __name__ == "__main__":
    for s in sys.argv[1:]:
        t0 = time.time(); raw = np.load(f'{HERE}/certificates/{s}.npy'); k = bad = 0; out = open(f'{HERE}/logs/p2_{s}.jsonl', 'w')
        print('START program 2', s, time.strftime('%F %T'), flush=True)
        for line in open(f'{HERE}/certificates/{s}.jsonl'):
            c = json.loads(line); G = raw[c['at']:c['at']+c['N']**2]
            r = check(c['kind'], c['n'], c['box'], c['p'], c['q'], hermitian(G.reshape(c['N'], c['N']))); k += 1; bad += not r[0]
            out.write(json.dumps(dict(id=c['id'], n=c['n'], box=c['box'], F=hashlib.sha256(G.tobytes()).hexdigest()[:24], ok=r[0], info=r[1], cells=r[2]))+'\n'); out.flush()
        print('RESULT program 2', s, k, 'certificates', bad, 'refused', '%.0f s' % (time.time()-t0), flush=True)
