"""Program 1 for long waves: ball arithmetic (python-flint, 80 bits), matrices from closed formulas in the bases e^m_j of Lemma 3.
Proves for a box [A1,A2] x [k1,k2], A = alpha^2, k = alpha*Re, and an azimuthal number n >= 0: the scaled problem of Section 9 has no eigenvalue on
the imaginary axis. Input: integers p, q, l, a number g > 0 and a Hermitian matrix F (untrusted).
usage: python long1.py l01 [l02 ...]     reads certificates_long/, writes logs/long1_l01.jsonl"""
import sys, os, json, hashlib
from fractions import Fraction as Fr
from math import comb
import numpy as np
from flint import arb, acb, acb_mat, ctx, fmpq
HERE = os.path.dirname(os.path.abspath(__file__)); ctx.prec = 80; SHEAR = Fr(1); HB = 6                       # HB: bandwidth of all matrices per family (asserted below)
def A_(x): x = Fr(x); return arb(fmpq(x.numerator, x.denominator))
def sq(x): return arb(x).sqrt()
def mat(b, f):                              # f(j) -> list of (i, value), columns j
    X = [[acb(0)]*b for _ in range(b)]
    for j in range(b):
        for i, v in f(j):
            if 0 <= i < b: X[i][j] = acb(v)
    return acb_mat(X)
def B(m, b): return mat(b, lambda j: [(j, 1/(2*sq((2*j+m+1)*(2*j+m+2)))), (j+1, -1/(2*sq((2*j+m+2)*(2*j+m+3))))])          # e^m_j in z^m
def X_(m, b): return mat(b, lambda j: [(j, arb(j+m+1)/sq((2*j+m+1)*(2*j+m+2))), (j-1, arb(j)/sq((2*j+m+1)*(2*j+m)) if j else arb(0))])  # r z^m_j in z^{m+1}
def Up(m, b): return mat(b, lambda j: [(j, arb(j+m+2)/sq((2*j+m+2)*(2*j+m+3))), (j-1, arb(j)/sq((2*j+m+1)*(2*j+m+2)) if j else arb(0))])  # r e^m_j in e^{m+1}
def Dn(m, b): return mat(b, lambda j: [(j, arb(j+m+1)/sq((2*j+m+2)*(2*j+m+3))), (j+1, arb(j+2)/sq((2*j+m+3)*(2*j+m+4)))])                # r e^{m+1}_j in e^m
def H(X): return X.conjugate().transpose()
def sub(X, r, c): return acb_mat([[X[i, j] for j in c] for i in r])
def stack(X, Y):                            # vertical
    return acb_mat([[X[i, j] for j in range(X.ncols())] for i in range(X.nrows())]+[[Y[i, j] for j in range(Y.ncols())] for i in range(Y.nrows())])
def hs(X, Y): return acb_mat([[X[i, j] for j in range(X.ncols())]+[Y[i, j] for j in range(Y.ncols())] for i in range(X.nrows())])
def add(P, Q): n = max(len(P), len(Q)); return [P[i]+Q[i] if i < len(P) and i < len(Q) else (P[i] if i < len(P) else Q[i]) for i in range(n)]
def mul(P, Q):
    R = [None]*(len(P)+len(Q)-1)
    for i, x in enumerate(P):
        for j, y in enumerate(Q): z = x*y; R[i+j] = z if R[i+j] is None else R[i+j]+z
    return R
def pieces(n, qq):
    """coefficient lists in A of M, K0, K1 (K = K0 + k K1) and of the base forms T0, T1 (part without g and part with g), indices < qq per family"""
    b = qq+12; I = mat(b, lambda j: [(j, 1)]); O = acb_mat(b, b); i1 = acb(0, 1)
    if n == 0:                              # w = sum c_j e^0_{j+1}; u_r = i sum (B_0 w)_{j+1} e^1_j
        E = mat(b, lambda j: [(j+1, 1)]); w = E; ur = (H(E)*(B(0, b)*E))*i1; comp = [(B(0, b), X_(0, b), [w], w), (B(1, b), X_(1, b), [ur], ur)]; D = []; M = []; C = []
        for c, (Bm, R, t, y) in enumerate(comp):
            z = Bm*y; rz = R*z; D.append(H(y)*y); M.append(H(z)*z); C.append((H(z)*z-H(rz)*rz)*i1)
        lift = (H(B(0, b)*w)*(H(X_(0, b))*(B(1, b)*ur)))*acb(-2*A_(SHEAR))
        K0 = [D[0], D[1]+M[0], M[1]]; K1 = [C[0]+lift, C[1]]; Mo = M; T = [K0, None, K1, None]; fam = 1
    else:
        S = mat(b, lambda j: [(j+1, 1)]); f = 1/(n*sq(2)); Lp = Up(n, b)*acb(0, -f); Lm = Dn(n-1, b)*acb(0, f); Dp = Dn(n, b)*acb(0, f); Dm = Up(n-1, b)*acb(0, -f)
        R2 = Dn(n, b)*Up(n, b)*acb(arb(1)/(n*n)); a = hs(I, O); w = hs(O, I); up = a+Lp*w; um = Lm*w-S*a; Lu = Dp*up+Dm*um
        B3 = [B(n+1, b), B(n, b), B(n-1, b)]; X3 = [X_(n+1, b), X_(n, b), X_(n-1, b)]; tests = [[a, Lp*w], [w], [S*a*acb(-1), Lm*w]]; tr = [up, w, um]
        D = [acb_mat(2*b, 2*b) for _ in range(2)]; Mo = [acb_mat(2*b, 2*b) for _ in range(2)]; K1 = [acb_mat(2*b, 2*b) for _ in range(2)]
        for Bm, R, t, y in zip(B3, X3, tests, tr):
            z = Bm*y; rz = R*z
            for i, ti in enumerate(t):
                zt = Bm*ti; D[i] += H(ti)*y; m0 = H(zt)*z; Mo[i] += m0; K1[i] += (m0-H(R*zt)*rz)*i1
        K0 = [D[0], D[1]+Mo[0], Mo[1]]; K1[0] += (H(B3[1]*w)*(H(X3[1])*(B3[0]*up)+X3[2]*(B3[2]*um)))*acb(-sq(2)*A_(SHEAR))         # -2 k r u_r
        Oa = acb_mat(b, 2*b); Pa = [stack(a, R2*w-Lu), stack(Oa, R2*Lu)]; Pg = [stack(Oa, w), stack(Oa, Lu)]                # test vectors of the base form
        T = [mul([H(P) for P in Q], K) for K in (K0, K1) for Q in (Pa, Pg)]; T = [T[0], T[1], T[2], T[3]]; fam = 2
        for X in mul([H(P) for P in Pa], Mo)+mul([H(P) for P in Pg], Mo):                                                  # the base form V is Hermitian
            s = list(range(qq))+list(range(b, b+qq)); Y = sub(X, s, s); Y = Y-H(Y)
            assert max(float(abs(Y[i, j]).upper()) for i in range(2*qq) for j in range(2*qq)) < 1e-18
    s = [c*b+j for c in range(fam) for j in range(qq)]; out = []
    for L in (Mo, K0, K1, *T): out.append(None if L is None else [sub(X, s, s) for X in L])
    for L in out:
        for X in L or []:
            for i in range(fam*qq):
                for j in range(fam*qq):
                    if abs(i % qq-j % qq) > HB:
                        assert abs(X[i, j]).upper() < 1e-18; X[i, j] = acb(0)       # exact zeros by the band lemma (sums of cancelling products appear as tiny balls)
    return out, fam
_C = {}
def get(n, qq):                             # matrices for the largest size asked so far; smaller sizes are sub-blocks
    if n not in _C or _C[n][1] < qq: _C.clear(); _C[n] = (pieces(n, qq), qq)
    return _C[n]
def bb(m, j): N = 2*j+m; return 1/(2*sq((N+1)*(N+2)))+1/(2*sq((N+2)*(N+3)))          # |f| <= bb |grad f| for index m and coefficients >= j
def tau_tail(n, q, k, A, g):                # Lemma (tail): T_base(c) >= t * sum d_i^2 |c_i|^2 for coefficients of index >= q
    k = k*abs(A_(SHEAR))                    # SHEAR = 1 (changed only by the controls)
    if n == 0: return 1-2*k*bb(0, q+1)**2*bb(1, q)
    bd = bb(n-1, q-1); bm = bb(n, q-1); bp = bb(n, q); rg = g.sqrt(); a = A/(n*n); best = None      # bb depends on 2j+m only: index n+1 from q-2 = index n-1 from q-1
    c0 = (1+A*(g+arb(1)/(n*n)))*bm/(n*rg)
    for x, y, ka in ((k*bd*bd/n, arb(0), c0+k*rg*bm*bd),                                              # |r d_r| <= |d|
                     (2*k*bp*bd*bd*(1+a), 2*k*bp*a*bm*bm, c0+k*bp*bd*a*bm/(n*rg)+k*rg*n*bp*bm*bd*(1+a))):   # |r d_r| = n |psi| <= n bp |v|
        tau = 1-(x+y)/2-(((x-y)/2)**2+ka*ka).sqrt()
        if best is None or tau > best: best = tau
    lam = sq(1+arb(1)/(n-1)) if n > 1 else arb(1); k1 = A*lam/(n*n); s = 1/(n*rg); return best/(1+k1+k1*(s if s > 1 else 1/s if s < 1 else s+1/s))**2
def posdef(E):                              # |W E W* - 1|_F < 1 proves E > 0
    N = E.nrows(); mid = np.array([[complex(float(E[i, j].real.mid()), float(E[i, j].imag.mid())) for j in range(N)] for i in range(N)]); mid = (mid+mid.conj().T)/2
    try: L = np.linalg.cholesky(mid)
    except np.linalg.LinAlgError: return False, float(np.linalg.eigvalsh(mid)[0])
    W = acb_mat([[acb(float(z.real), float(z.imag)) for z in r] for r in np.linalg.inv(L)]); G = W*E*H(W); s = arb(0)
    for i in range(N):
        for j in range(N): z = G[i, j]-(1 if i == j else 0); s += z.real*z.real+z.imag*z.imag
    return bool(s < 1), float(s.upper())
def check(n, box, p, q, l, g, F):
    ctx.prec = 80
    A1, A2, k1, k2 = [Fr(x) for x in box]; g = Fr(g)
    if not (0 <= A1 <= A2 and 0 <= k1 <= k2 and g > 0 and p >= 1 and l >= 1 and q >= p+HB and q >= 3): return False, 'format'
    Q = q+l; ((M, K0, K1, T0a, T0g, T1a, T1g), fam), qq = get(n, Q+2*HB); F = np.asarray(F, complex); F = (F+F.conj().T)/2
    if F.shape != (fam*p, fam*p) or not np.isfinite(F).all(): return False, 'F'
    gb = A_(g); aA = A_(A2); ak = A_(k2); t = tau_tail(n, q, ak, aA, gb)
    if not t > 0: return False, 'tail %.3g' % float(t.mid())
    co = lambda s: [f*qq+j for f in range(fam) for j in range(s)]; ix = co(Q); d2 = [arb(1)]*Q if fam == 1 else [arb(2)]*Q+[gb]*Q; N = fam*Q; ps = co(p)
    base = lambda a, G, i, j, e: (a[e][i, j] if e < len(a) else acb(0))+(gb*G[e][i, j] if G and e < len(G) else acb(0)); nd = max(len(T0a), len(T1a), 3 if fam == 1 else 4)
    # localisation error (Lemma): eps_i = 1/2 sum_j |T_ij| (phi_i-phi_j)^2 / (d_i d_j), T = Hermitian part of the base form, bounded over the box
    phi = lambda j: min(max(j-q, 0), l); c = arb.pi()**2/(8*l*l); eps = {}
    for f in range(fam):
        for i in range(q-HB, Q+HB):
            s = arb(0); di = sq(1 if fam == 1 else (2 if f == 0 else gb))
            for f2 in range(fam):
                dj = sq(1 if fam == 1 else (2 if f2 == 0 else gb))
                for j in range(max(i-HB, 0), i+HB+1):
                    w = (phi(i)-phi(j))**2
                    if w:
                        I, J = f*qq+i, f2*qq+j; h = lambda a, G, e: abs(base(a, G, I, J, e)+base(a, G, J, I, e).conjugate())/2
                        s += sum((aA**e*(h(T0a, T0g, e)+ak*h(T1a, T1g, e)) for e in range(nd)), arb(0))*w/(di*dj)
            eps[f, i] = s*c
            if not eps[f, i] < t: return False, 'localisation %.3g tail %.3g' % (float(eps[f, i].mid()), float(t.mid()))
    Fb = acb_mat([[acb(float(z.real), float(z.imag)) for z in r] for r in F]); Mp = [H(sub(X, ps, ix)) for X in M]; worst = 0.; h = A_(A2-A1); a = A_(A1)
    half = acb(arb(1)/2)
    for k in ({k1, k2}):
        kb = acb(A_(k)); T = [acb_mat(N, N) for _ in range(4)]
        for e in range(4):
            for L, s in ((T0a, acb(1)), (T0g, acb(gb)), (T1a, kb), (T1g, kb*gb)):
                if L and e < len(L): T[e] += sub(L[e], ix, ix)*s
        K = [sub(K0[e], ps, ix)+(sub(K1[e], ps, ix)*kb if e < len(K1) else 0*sub(K0[e], ps, ix)) for e in range(3)]; FK = [Fb*X for X in K]
        for i in range(2):
            for j in range(3): T[i+j] += Mp[i]*FK[j]
        T = [(X+H(X))*half for X in T]
        for f in range(fam):
            for i in range(q-HB, Q): T[0][f*Q+i, f*Q+i] -= acb(eps[f, i]*d2[f*Q+i])
        De = []
        for i in range(4):
            X = acb_mat(N, N)
            for j in range(i, 4): X += T[j]*acb(comb(j, i)*a**(j-i)*h**i)
            De.append(X)
        for r in (range(4) if h > 0 else range(1)):   # Bernstein coefficients on [A1,A2]
            X = De[0]
            for i in range(1, r+1): X = X+De[i]*acb(arb(comb(r, i))/comb(3, i))
            sc = [arb(2)**round(-0.5*float(np.log2(max(float(X[i, i].real.mid()), 1e-6)))) for i in range(N)]   # scaling by powers of two
            ok, s = posdef(acb_mat([[X[i, j]*sc[i]*sc[j] for j in range(N)] for i in range(N)]))
            if not ok: return False, 'E(k=%s, Bernstein %d) %.2e' % (k, r, s)
            worst = max(worst, s)
    return True, 'residual^2 < 1e-20' if worst < 1e-20 else 'residual^2 %.1e' % worst
def analytic(n, k, A, gamma):               # Lemma (large n): no F, all indices; holds for n and, with g = gamma/n^2, for every larger n
    ctx.prec = 80
    if n == 0: return bool(1-2*A_(k)*bb(0, 1)**2*bb(1, 0) > 0)
    k, A = A_(k), A_(A); ga = A_(gamma); bd = bb(n-1, 0); bm = bb(n, 0); x = k*bd*bd/n; ka = (1+A*(ga+1)/(n*n))*bm/ga.sqrt()+k*ga.sqrt()*bm*bd/n
    return bool(1-x > ka*ka)
def unpack(G): G = G.astype(float); L = np.tril(G, -1)+1j*np.triu(G, 1).T; return L+L.conj().T+np.diag(np.diag(G))
if __name__ == "__main__":
    os.makedirs(HERE+'/logs', exist_ok=True)
    for s in sys.argv[1:]:
        D = np.load(f'{HERE}/certificates_long/{s}.npy', mmap_mode='r'); cnt = bad = 0; out = open(f'{HERE}/logs/long1_{s}.jsonl', 'w')
        for c in map(json.loads, open(f'{HERE}/certificates_long/{s}.jsonl')):
            N = c['N']; G = np.array(D[c['at']:c['at']+N*N]); r = check(c['n'], c['box'], c['p'], c['q'], c['l'], c['g'], unpack(G.reshape(N, N))); cnt += 1; bad += not r[0]
            out.write(json.dumps(dict(id=c['id'], n=c['n'], box=c['box'], F=hashlib.sha256(G.tobytes()).hexdigest()[:24], ok=bool(r[0]), info=r[1]))+'\n'); out.flush()
        print('RESULT long waves, program 1', s, cnt, 'certificates', bad, 'refused', flush=True)
