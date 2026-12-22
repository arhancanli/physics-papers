"""Program 1: ball arithmetic (python-flint, 80 bits). Checks stability certificates of pipe flow on parameter boxes.

A certificate is a box [a1,a2] x [R1,R2] in (alpha, Re), an azimuthal number n, two integers p <= q-4 and a Hermitian matrix F.
The program proves that the matrices V(alpha) and E(alpha,Re) of Section 6 of the paper are positive definite on the whole box:
  * all entries are polynomials in alpha (degree 4 and 6) and affine in Re, computed exactly up to rounding, which the balls enclose;
  * Re: the two ends R1, R2 are enough;   alpha: all Bernstein coefficient matrices on [a1,a2] are proved positive definite;
  * a Hermitian ball matrix E is positive definite if |W E W* - 1|_F < 1 for some W (W is an approximate inverse Cholesky factor).
The matrix F is untrusted input: a wrong F can only make the check fail.

usage: python program1.py strip [strip ...]     (e.g. s01 s02; reads certificates/, writes logs/p1_<strip>.jsonl)
kinds: pipe (n >= 1), axi (n = 0, meridional part), channel (plane Poiseuille, two-dimensional modes; only for the controls)"""
import sys, os, json, time, hashlib
from fractions import Fraction as Fr
from math import comb
import numpy as np
from flint import arb, acb, acb_mat, ctx, fmpq
ctx.prec = 80
HERE = os.path.dirname(os.path.abspath(__file__))
SHEAR = Fr(1)                 # factor of the term u_r W'; 1 for the true problem, changed only by the controls

def A(x):
    x = Fr(x); return arb(fmpq(x.numerator, x.denominator))
def sq(x): return arb(x).sqrt()
def zeros(b): return [[acb(0)]*b for _ in range(b)]

# ---- operators in the bases z^m_j (L2-orthonormal) and e^m_j (Dirichlet-orthonormal) ------------------------------------------
def Bdisk(m, b):              # e^m_j = beta_j z_j - gamma_j z_{j+1}
    X = zeros(b)
    for j in range(b):
        X[j][j] = acb(1/(2*sq((2*j+m+1)*(2*j+m+2))))
        if j+1 < b: X[j+1][j] = acb(-1/(2*sq((2*j+m+2)*(2*j+m+3))))
    return acb_mat(X)
def Rdisk(m, b):              # multiplication by r, index m -> m+1
    X = zeros(b)
    for j in range(b):
        X[j][j] = acb(arb(j+m+1)/sq((2*j+m+1)*(2*j+m+2)))
        if j > 0: X[j-1][j] = acb(arb(j)/sq((2*j+m+1)*(2*j+m)))
    return acb_mat(X)
def Bchan(b):                 # channel: e_j = (L_j - L_{j+2})/sqrt(2(2j+3)), l_i = sqrt((2i+1)/2) L_i
    X = zeros(b)
    for j in range(b):
        X[j][j] = acb(1/sq((2*j+3)*(2*j+1)))
        if j+2 < b: X[j+2][j] = acb(-1/sq((2*j+3)*(2*j+5)))
    return acb_mat(X)
def Ychan(b):                 # channel: multiplication by y
    X = zeros(b)
    for j in range(b-1): X[j+1][j] = X[j][j+1] = acb(arb(j+1)/sq((2*j+1)*(2*j+3)))
    return acb_mat(X)
def eye(b): return acb_mat([[acb(1) if i == j else acb(0) for j in range(b)] for i in range(b)])
def H(X): return acb_mat([[X[j, i].conjugate() for j in range(X.nrows())] for i in range(X.ncols())])
def sub(X, rows, cols): return acb_mat([[X[i, j] for j in cols] for i in rows])

def pieces(kind, n, qq, rot=0):
    """M = sum a^i M[i] (i<=2), K = sum a^i (K0[i] + Re K1[i]) (i<=4), coordinates with index < qq in each family.
    The products are formed with 4 more indices, so that every retained entry is the entry of the infinite matrix."""
    b = qq+4; I = eye(b); Z0 = acb_mat(b, b); g = arb(fmpq(SHEAR.numerator, SHEAR.denominator))
    if kind == 'pipe':        # c = (y+, yw);  y-_i = sqrt2 i a (B_n yw)_i - y+_{i-1};   components (y+, yw, y-)
        assert n >= 1
        fam = 2; Bp, Bw, Bm = Bdisk(n+1, b), Bdisk(n, b), Bdisk(n-1, b)
        S = acb_mat([[acb(1) if i == j+1 else acb(0) for j in range(b)] for i in range(b)])
        def hs(X, Y): return acb_mat([[X[i, j] for j in range(b)]+[Y[i, j] for j in range(b)] for i in range(b)])
        Nc = [(hs(I, Z0), hs(Z0, Z0)), (hs(Z0, I), hs(Z0, Z0)), (hs(-S, Z0), hs(Z0, Bw*acb(0, sq(2))))]
        Bs = [Bp, Bw, Bm]; r2 = []
        for m in (n+1, n, n-1): Rm = Rdisk(m, b); r2.append(H(Rm)*Rm)
        lift = [(0, H(Rdisk(n, b))*acb(-g*sq(2))), (2, Rdisk(n-1, b)*acb(-g*sq(2)))]; w = 1; rotc = [1, 0, -1]
        sel = list(range(qq))+list(range(b, b+qq))
    else:                     # w = sum_j c_j e_{j+1};  u_i = i a (B w)_{i+1};  components (w, u)
        fam = 1
        if kind == 'axi':
            Bw, Bu = Bdisk(0, b), Bdisk(1, b); r2 = [H(Rdisk(m, b))*Rdisk(m, b) for m in (0, 1)]; lf = H(Rdisk(0, b))*acb(-2*g)
        else:
            assert kind == 'channel'; Bw = Bu = Bchan(b); Y = Ychan(b); r2 = [Y*Y, Y*Y]; lf = Y*acb(-2*g)
        Up = acb_mat([[acb(1) if j == i+1 else acb(0) for j in range(b)] for i in range(b)]); Emb = H(Up)
        Nc = [(Emb, Z0), (Z0, Up*Bw*Emb*acb(0, 1))]; Bs = [Bw, Bu]; lift = [(1, lf)]; w = 0; rotc = [0, 0]
        sel = list(range(qq))
    Zc = [(Bs[c]*Nc[c][0], Bs[c]*Nc[c][1]) for c in range(len(Bs))]; nc = Nc[0][0].ncols()
    def O(k): return [acb_mat(nc, nc) for _ in range(k)]
    M, K0, K1 = O(3), O(5), O(5)
    for c in range(len(Bs)):
        for i in range(2):
            for j in range(2):
                G = H(Zc[c][i]); M[i+j] += G*Zc[c][j]; K0[i+j] += H(Nc[c][i])*Nc[c][j]        # L2 and Dirichlet products
                K1[i+j+1] += (G*Zc[c][j]-G*(r2[c]*Zc[c][j]))*acb(0, 1)                           # i a (1-r^2)
                if rot and rotc[c]: K0[i+j] += G*Zc[c][j]*(acb(0, 1)*acb(A(rot))*rotc[c])       # control flow only
    for i in range(3): K0[i+2] += M[i]                                                         # a^2 |u|^2
    for c, Lm in lift:                                                                         # -2 r u_r w
        for i in range(2):
            for j in range(2): K1[i+j] += H(Zc[w][i])*(Lm*Zc[c][j])
    out = tuple([sub(X, sel, sel) for X in L] for L in (M, K0, K1)); bw = 6 if kind == 'channel' else 3
    for L in out:
        for X in L:
            for i in range(fam*qq):
                for j in range(fam*qq):
                    if abs(i % qq-j % qq) > bw: assert X[i, j] == 0, ('bandwidth', kind, n, i, j)
    return out+(fam,)

def tail_b2(kind, n, q):
    """upper bound of |u|^2/|y|^2 for fields with coefficients of index >= q (Schur test; Lemma 6 of the paper)"""
    if kind == 'channel': return (1/sq((2*q+3)*(2*q+1))+1/sq((2*q+3)*(2*q+5)))**2
    m = max(n-1, 0); return (1/(2*sq((2*q+m+1)*(2*q+m+2)))+1/(2*sq((2*q+m+2)*(2*q+m+3))))**2

def posdef(E):
    """proves that every Hermitian matrix in the ball matrix E is positive definite: |W E W* - 1|_F < 1"""
    N = E.nrows(); mid = np.array([[complex(float(E[i, j].real.mid()), float(E[i, j].imag.mid())) for j in range(N)] for i in range(N)])
    mid = (mid+mid.conj().T)/2
    try: L = np.linalg.cholesky(mid)
    except np.linalg.LinAlgError: return False, float(np.linalg.eigvalsh(mid)[0])
    W = acb_mat([[acb(float(z.real), float(z.imag)) for z in r] for r in np.linalg.inv(L)]); G = W*E*H(W); s = arb(0)
    for i in range(N):
        for j in range(N): z = G[i, j]-(1 if i == j else 0); s += z.real*z.real+z.imag*z.imag
    return bool(s < 1), float(s.mid())+float(s.rad())

_C = {}
def check(kind, n, box, p, q, F, rot=0):
    a1, a2, R1, R2 = [Fr(x) for x in box]
    if not (0 <= a1 <= a2 and 0 <= R1 <= R2 and p >= 1 and q >= p+4): return False, 'format'
    if (kind == 'pipe') != (n >= 1) or kind not in ('pipe', 'axi', 'channel'): return False, 'format'
    qq = q+4; key = (kind, n, qq, Fr(rot), SHEAR)
    if key not in _C: _C.clear(); _C[key] = pieces(kind, n, qq, rot)
    M, K0, K1, fam = _C[key]; F = np.asarray(F, dtype=complex); F = (F+F.conj().T)/2
    if F.shape != (fam*p, fam*p) or not np.isfinite(F).all(): return False, 'F'
    Fb = acb_mat([[acb(float(z.real), float(z.imag)) for z in r] for r in F])
    ps = [f*qq+j for f in range(fam) for j in range(p)]; N = fam*qq; h = A(a2-a1); a = A(a1)
    def bernstein(P):         # polynomial in alpha (list of coefficient matrices) -> Bernstein coefficient matrices on [a1,a2]
        d = len(P)-1; D = []
        for i in range(d+1):
            X = acb_mat(P[0].nrows(), P[0].ncols())
            for j in range(i, d+1): X += P[j]*acb(arb(comb(j, i))*a**(j-i)*h**i)
            D.append(X)
        return [sum((D[i]*acb(arb(comb(k, i))/comb(d, i)) for i in range(1, k+1)), D[0]) for k in range(d+1)]
    # V = M + M F M on the first p indices
    Mp = [sub(X, ps, ps) for X in M]; FM = [Fb*X for X in Mp]; V = [acb_mat(fam*p, fam*p) for _ in range(5)]
    for i in range(3):
        V[i] += Mp[i]
        for j in range(3): V[i+j] += Mp[i]*FM[j]
    for k, X in enumerate(bernstein(V)):
        ok, s = posdef(X)
        if not ok: return False, 'V not positive (Bernstein %d, %.2e)' % (k, s)
    # E = Hermitian part of (1 + M F) K on indices < q+4, the block of the indices q..q+3 replaced by tau
    Mc = [sub(X, range(N), ps) for X in M]; b2 = tail_b2(kind, n, q); worst = 0.; g = abs(arb(fmpq(SHEAR.numerator, SHEAR.denominator)))
    t = [f*qq+j for f in range(fam) for j in range(q, qq)]
    for R in (R1, R2):
        Rb = A(R); tau = 1-g*Rb*b2
        if not tau > 0: return False, 'tail'
        K = [K0[i]+K1[i]*acb(Rb) for i in range(5)]; T = [acb_mat(N, N) for _ in range(7)]; FK = [Fb*sub(X, ps, range(N)) for X in K]
        for i in range(5): T[i] += K[i]
        for i in range(3):
            for j in range(5): T[i+j] += Mc[i]*FK[j]
        T = [(X+H(X))*acb(arb(1)/2) for X in T]
        for i in t:
            for j in t:
                for d in range(7): T[d][i, j] = acb(0)
            T[0][i, i] = acb(tau)
        for k, X in enumerate(bernstein(T)):
            ok, s = posdef(X)
            if not ok: return False, 'E not positive (Re %s, Bernstein %d, %.2e)' % (R, k, s)
            worst = max(worst, s)
    return True, 'largest residual^2 %.1e' % worst

def unpack(G):                # real square matrix G -> Hermitian F: Re F in the lower triangle, Im F (of the lower entries) in the upper
    G = G.astype(float); L = np.tril(G, -1)+1j*np.triu(G, 1).T; return L+L.conj().T+np.diag(np.diag(G))

if __name__ == "__main__":
    for s in sys.argv[1:]:
        t0 = time.time(); D = np.load(f'{HERE}/certificates/{s}.npy', mmap_mode='r'); n1 = bad = 0; out = open(f'{HERE}/logs/p1_{s}.jsonl', 'w')
        print('START program 1', s, time.strftime('%F %T'), flush=True)
        for l in open(f'{HERE}/certificates/{s}.jsonl'):
            c = json.loads(l); N = c['N']; G = np.array(D[c['at']:c['at']+N*N])
            r = check(c['kind'], c['n'], c['box'], c['p'], c['q'], unpack(G.reshape(N, N))); n1 += 1; bad += not r[0]
            out.write(json.dumps(dict(id=c['id'], n=c['n'], box=c['box'], F=hashlib.sha256(G.tobytes()).hexdigest()[:24], ok=r[0], info=r[1]))+'\n'); out.flush()
        print('RESULT program 1', s, n1, 'certificates', bad, 'refused', '%.0f s' % (time.time()-t0), flush=True)
