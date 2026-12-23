#!/usr/bin/env python3
"""Program A: certificate for all numbers of the paper (Theorem 1.1, Tables 2 and 3).

Matrices of one plaquette with its localised electron: double precision, sector by sector; the residuals of the
eigenvector matrices are evaluated in ball arithmetic, and all later quantities carry pads (Section 10.2 of the paper)
that cover these residuals, the rounding of the sums, and every V in [V_c-EPS, V_c].  All inequalities of the chain:
ball arithmetic (python-flint).

usage:  certificate_a.py                                  the seven cases of Table 3
        certificate_a.py --case 1/LAM TFAC V1 V2          one case: lambda=1/LAM, T <= TFAC lambda^2, V1 <= (V_c-V)/lambda^2 <= V2
        options --plaquettes n (default 4), --uncoupled (V=0: localised electron not coupled to its plaquette)
exit status 0: proved; 2: refused, with the reason."""
import argparse, itertools, sys, time
from math import comb
import numpy as np
from flint import arb, arb_mat, fmpq, fmpq_mat, ctx
from scipy.optimize import linprog, minimize_scalar

ap = argparse.ArgumentParser()
ap.add_argument('--case', nargs=4); ap.add_argument('--plaquettes', type=int, default=4); ap.add_argument('--uncoupled', action='store_true')
arg = ap.parse_args(); n = arg.plaquettes; ctx.prec = 80; t0 = time.time()
U, TP, EPS = 5.0, 6.0, 8.5e-6

def refuse(why): print('REFUSED: ' + why); sys.exit(2)
up = lambda x: float(x.upper()) if isinstance(x, arb) else float(x)
lo = lambda x: float(x.lower()) if isinstance(x, arb) else float(x)
UB = lambda x: arb(x.upper()) if isinstance(x, arb) else arb(x)
LB = lambda x: arb(x.lower()) if isinstance(x, arb) else arb(x)
ball = lambda x, r: arb(float(x), float(r))
sq = lambda x: x.sqrt() if isinstance(x, arb) else arb(x).sqrt()
least = lambda *a: min((UB(x) for x in a), key=lambda y: float(y.mid()))
amat = lambda M: arb_mat([[arb(float(x)) for x in r] for r in M])

def positive_definite(M):                      # Cholesky in balls
    m = M.nrows(); L = [[None]*m for _ in range(m)]
    for i in range(m):
        for j in range(i+1):
            s = M[i, j]
            for k in range(j): s -= L[i][k]*L[j][k]
            if i == j:
                if not s > 0: return False
                L[i][i] = s.sqrt()
            else: L[i][j] = s/L[j][j]
    return True

def largest(M):                                # upper bound of the largest eigenvalue of a symmetric matrix of doubles
    M = (np.asarray(M)+np.asarray(M).T)/2; v = float(np.linalg.eigvalsh(M)[-1]); pad = 1e-7*(1+abs(v)); m = len(M)
    K = arb_mat(m, m, [arb(v+pad)*(1 if i == j else 0)-arb(float(M[i, j])) for i in range(m) for j in range(m)])
    assert positive_definite(K); return v+pad

# ------------------------------------------------------------------ 1. one plaquette with its localised electron
BAS = {k: [c for c in range(16) if bin(c).count('1') == k] for k in range(5)}; POS = {k: {c: i for i, c in enumerate(b)} for k, b in BAS.items()}
OCC = {k: np.array([[c >> x & 1 for x in range(4)] for c in b], float) for k, b in BAS.items()}
def hopping(k):
    M = np.zeros((len(BAS[k]),)*2)
    for j, c in enumerate(BAS[k]):
        for y in range(4):
            for x in ((y+1) % 4, (y-1) % 4):
                if c >> y & 1 and not c >> x & 1:
                    d = c ^ (1 << y); M[POS[k][d | 1 << x], j] -= (-1)**(bin(c & ((1 << y)-1)).count('1')+bin(d & ((1 << x)-1)).count('1'))
    return M
def plaquette(nu, nd):
    a, b = len(BAS[nu]), len(BAS[nd]); dia = U*((OCC[nu][:, None, :]-.5)*(OCC[nd][None, :, :]-.5)).sum(2).ravel()
    return np.kron(hopping(nu), np.eye(b))+np.kron(np.eye(a), hopping(nd))+np.diag(dia)
EN = [min(np.linalg.eigvalsh(plaquette(a, N-a))[0] for a in range(max(0, N-4), min(4, N)+1)) for N in range(9)]
Vc = float(np.sqrt((TP+EN[2]-EN[4])**2-TP**2)); V = 0.0 if arg.uncoupled else Vc
TX, TZ = np.array([[0, 1.], [1, 0]]), np.diag([1., -1.])
def sector(nu, nd): H = plaquette(nu, nd); I = np.eye(len(H)); return np.kron(H, np.eye(2))+(nu+nd-4)*V/2*np.kron(I, TZ)-TP*np.kron(I, TX)
EIG = {}; eta = 0.0
for nu in range(5):
    for nd in range(5):
        H = sector(nu, nd); e, Q = np.linalg.eigh(H); EIG[nu, nd] = (e, Q); m = len(e)
        if nu <= nd:
            Qa = amat(Q); I = arb_mat(m, m, [arb(int(i == j)) for i in range(m) for j in range(m)]); fro = lambda M: up(sum((M[i, j]*M[i, j] for i in range(m) for j in range(m)), arb(0)).sqrt())
            R = amat(H)*Qa-arb_mat(m, m, [Qa[i, j]*arb(float(e[j])) for i in range(m) for j in range(m)]); eta = max(eta, fro(R), 50*fro(Qa.transpose()*Qa-I))
e0 = EIG[2, 2][0][0]; low = [EIG[h, h][0][0]-e0 for h in (1, 2, 3)]
odd = min(EIG[s][0][0] for s in EIG if sum(s) % 2)-e0; even = sorted(x-e0 for s in EIG if sum(s) % 2 == 0 for x in EIG[s][0])
print('one plaquette: V_c=%.10f  lowest levels N=2,4,6: %.1e %.1e %.1e  residuals<=%.1e' % (Vc, *low, eta))
if max(map(abs, low)) > 1e-9: refuse('the lowest levels with N=2, 4, 6 are not equal: %.4f %.4f %.4f' % tuple(low))
if not (abs(even[0])+abs(even[2]) < 1e-9 and even[3] > .2 and odd > .2): refuse('another level lies too low')
dk = 2*EPS+10*eta; df = EPS/(2*np.sqrt(TP**2+V*V))*1.01+20*eta/.3           # change of k and of the three vectors f_m with V, plus residuals
Go, Ge = arb(odd-dk), arb(even[3]-dk); print('Gamma>=%.6f  Gamma_e>=%.6f' % (float(Go.mid()), float(Ge.mid())))
eps = lambda N: (V*(N-4)/2-np.sqrt(TP**2+V*V*(N-4)**2/4), V*(N-4)/2+np.sqrt(TP**2+V*V*(N-4)**2/4))         # one localised electron, N on the plaquette
glue = [min(EN[N]-U-V*N/2+sum(sorted(eps(N)*2)[:g]) for N in range(9)) for g in range(5)]
print('localised electrons 0..4, cost against 1 with G=30:', ' '.join('%.4f' % (glue[g]+30*g*(g-1)/2-glue[1]) for g in range(5)))
assert all(glue[g]+30*g*(g-1)/2-glue[1] > 1.3275 for g in (0, 2, 3, 4))

# ------------------------------------------------------------------ 2. letters on the three levels, second order
ORB = [np.array([1, 0, -1, 0])/np.sqrt(2), np.array([0, 1, 0, -1])/np.sqrt(2)]; MODE = [(w, sp) for w in ORB for sp in (0, 1)]      # A up, A dn, E up, E dn
lower, zz = np.array([[0, 1.], [0, 0]]), np.diag([1., -1.]); BATH = []
for k in range(4):
    M = np.eye(1)
    for j in range(4): M = np.kron(M, zz if j < k else lower if j == k else np.eye(2))
    BATH.append(M)
def create(w, sp, nu, nd):                     # matrix of sum_x w_x c*_{x,sp} from the sector (nu,nd)
    k = nu if sp == 0 else nd; M = np.zeros((len(BAS[k+1]), len(BAS[k])))
    for j, c in enumerate(BAS[k]):
        for x in range(4):
            if w[x] != 0 and not c >> x & 1: M[POS[k+1][c | 1 << x], j] += w[x]*(-1)**bin(c & ((1 << x)-1)).count('1')
    M = np.kron(M, np.eye(len(BAS[nd]))) if sp == 0 else (-1)**nu*np.kron(np.eye(len(BAS[nu])), M); return np.kron(M, np.eye(2))
def letters(v, s):                             # all letters on a vector of the sector s: {(mode,+-1): (sector, vector, bath operator)}
    o = {}
    for k, (w, sp) in enumerate(MODE):
        a = (s[0]+(sp == 0), s[1]+(sp == 1)); c = (s[0]-(sp == 0), s[1]-(sp == 1))
        if max(a) <= 4: o[k, 1] = (a, create(w, sp, *s)@v, BATH[k])
        if min(c) >= 0: o[k, -1] = (c, create(w, sp, *c).T@v, -BATH[k].T)
    return o
SEC = [(1, 1), (2, 2), (3, 3)]; f = [EIG[s][1][:, 0].copy() for s in SEC]; spec = lambda s, v: (EIG[s][0]-e0, EIG[s][1].T@v)
for h in (1, 2):                               # signs: the word A*_up e^{-sk} E*_dn is positive in both steps
    l = letters(f[h], SEC[h])[0, -1]; r = letters(f[h-1], SEC[h-1])[3, 1]; e, x = spec(*l[:2]); y = spec(*r[:2])[1]
    if (x*y/e).sum() < 0: f[h] = -f[h]
LL = [letters(f[h], SEC[h]) for h in range(3)]; KEYS = [(k, t) for k in range(4) for t in (1, -1)]; W = {}
for i in KEYS:
    for j in KEYS:
        for g in range(3):
            for h in range(3):
                l = LL[g].get((i[0], -i[1])); r = LL[h].get(j)
                if l is None or r is None or l[0] != r[0]: continue
                e, x = spec(*l[:2]); y = spec(*r[:2])[1]
                if abs(x*y).max() > 1e-13: W.setdefault((i, j), {})[g, h] = (e, x*y)
S1 = np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]])/np.sqrt(2); iS2 = np.array([[0, -1, 0], [1, 0, -1], [0, 1, 0]])/np.sqrt(2); XY = np.kron(S1, S1)+np.kron(iS2, iS2)
H9 = np.zeros((9, 9))                          # -h_b/lambda^2 on the nine states of two units, formula (3.4)
for T_ in W.values():
    for (a, c), (e1_, w1) in T_.items():
        for (a2, c2), (e2_, w2) in T_.items(): H9[3*a+a2, 3*c+c2] += (np.outer(w1, w2)/(e1_[:, None]+e2_[None, :])).sum()
GoF = float(Go.mid()); ph = 4.9*(4*df/(2*GoF)+2*dk/(4*GoF**2))+1e-9
Jm = H9[4, 0]; dg = np.diag(H9).reshape(3, 3); assert abs(H9-Jm*XY-np.diag(np.diag(H9))).max() < 1e-9
Jh = ball(Jm, ph); c0 = ball(dg[1, 1], ph); ee = ball(dg[0, 1]-dg[1, 1], 2*ph); DJ = ball((dg[0, 0]-dg[0, 2])/2, ph); gJ = ball((dg[0, 0]+dg[0, 2])/2-dg[1, 1]-2*(dg[0, 1]-dg[1, 1]), 4*ph)
Dl, cc, gg = DJ/Jh, c0/Jh, UB(gJ/Jh); assert ee > 0 and cc > 0
print('second order: J=%.6f Delta=%.6f c0/J=%.6f e/J=%.6f g/J=%.6f  pad %.1e' % (Jm, float(Dl.mid()), float(cc.mid()), float((ee/Jh).mid()), float((gJ/Jh).mid()), ph))
# integrals over s in [0,l]: upper and lower sums over 3000 cells
l = 1.25/GoF; Nc = 3000; h_ = l/Nc; s = np.linspace(0, l, Nc+1)
eR, wR = W[(0, 1), (3, 1)][1, 0]; Rk = np.exp(-np.outer(s, eR))@wR; pR = 2*df+s[1:]*dk+h_*(np.abs(wR)@np.abs(eR))/2+1e-10
Ru = np.maximum(Rk[1:], Rk[:-1])+pR; Rl = np.minimum(Rk[1:], Rk[:-1])-pR; assert Rl.min() > 0           # rho>0 on [0,l]
assert abs(abs(H9[4, 0])-4*(np.outer(wR, wR)/(eR[:, None]+eR[None, :])).sum()) < 1e-9
same = [abs(np.exp(-np.outer(s[::300], e_))@w_) for k_, T_ in W.items() if k_[0][1] == k_[1][1] for (e_, w_) in T_.values()]; same = [y for y in same if y.max() > 1e-9]
assert len(same) == 16 and max(abs(y-abs(Rk[::300])).max() for y in same) < 1e-9                          # Lemma 2.3: eight words, two steps, one function
a2 = np.zeros((Nc, 3)); ka2 = np.zeros((Nc, 3))
for g in range(3):
    for x in LL[g].values(): e, y = spec(*x[:2]); E = np.exp(-2*np.outer(s[:-1], e)); a2[:, g] += E@(y*y); ka2[:, g] += E@(y*y*e*e)
au = np.sqrt(a2.max(1))+3*(df+s[1:]*dk)+1e-9; kau = np.sqrt(ka2.max(1))
def bath_gram(vecs):                           # sum_j (T v_j)^*(T v_j)/tau^2 on 3 levels x 16 bath states
    M = np.zeros((48, 48))
    for pr in vecs:
        Q = [letters(q[1], q[0]) if q is not None else {} for q in pr]
        for a in range(3):
            for c in range(3):
                for (s1, v1, B1) in Q[a].values():
                    for (s2, v2, B2) in Q[c].values():
                        if s1 == s2: M[16*a:16*a+16, 16*c:16*c+16] += (v1@v2)*(B1.T@B2)
    return M
def moved(v):
    r = []
    for k in KEYS:
        pr = []
        for g in range(3):
            x = LL[g].get(k)
            if x is None: pr.append(None); continue
            e, Qm = EIG[x[0]]; pr.append((x[0], Qm@(np.exp(-v*(e-e0))*(Qm.T@x[1]))))
        r.append(pr)
    return r
cP = arb(np.sqrt(largest(bath_gram([[(SEC[g], f[g]) for g in range(3)]])))+1e-4)
Nb = 100; st = Nc//Nb; Bu = np.zeros(Nc)
for c in range(Nb): Bu[c*st:(c+1)*st] = np.sqrt(largest(bath_gram(moved(s[c*st]))))+4*(h_*st)*kau[c*st]+12*(df+l*dk)+1e-8
Iu = lambda y: arb(float((y*h_).sum()*(1+1e-10))); Il = lambda y: arb(float((y*h_).sum()/(1+1e-10))); bet = np.cumsum(Bu)*h_; alp = np.cumsum(au)*h_
kl = 4*Il(Rl**2); r0 = Iu(Ru); IRa = Iu(Ru*au); IRal = Iu(Ru*au*(l-s[:-1])/2); IRb = Iu(Ru*bet); IRalp = Iu(Ru*alp)
# norms on the three levels
allsec = sorted({x[0] for g in range(3) for x in LL[g].values()}); off = {}; o = 0
for x in allsec: off[x] = o; o += len(EIG[x][0])
C = []
for k in KEYS:
    m = np.zeros((3, o))
    for g in range(3):
        x = LL[g].get(k)
        if x is not None: m[g, off[x[0]]:off[x[0]]+len(x[1])] = x[1]
    C.append(m)
G4 = np.einsum('iax,jbx->ijab', np.array(C), np.array(C)); tPP = arb(np.sqrt(largest(np.einsum('ijab,ijcd->acbd', G4, G4).reshape(9, 9)))+1e-4); assert tPP*tPP < arb('4.9')
Uo, So, _ = np.linalg.svd(np.concatenate(C).T, full_matrices=False); Q = Uo[:, So > 1e-9]; bar = [KEYS.index((k[0], -k[1])) for k in KEYS]
gram = lambda X: arb(np.sqrt(largest(X@X.T if X.shape[0] <= X.shape[1] else X.T@X))+1e-4)
tME = gram(sum(np.kron(C[bar[i]]@Q, (C[i]@Q).T) for i in range(8))); tCu = gram(sum(np.kron(C[bar[i]]@Q, (C[bar[i]]@Q).T) for i in range(8)))
def Dstar(nu, nd):                             # D* = 2(A*_up E*_dn + E*_up A*_dn), formula (1.5)
    return 2*(create(ORB[0], 0, nu, nd+1)@create(ORB[1], 1, nu, nd)+create(ORB[1], 0, nu, nd+1)@create(ORB[0], 1, nu, nd))
D1, D2 = Dstar(1, 1), Dstar(2, 2); c1, c2 = f[1]@D1@f[0], f[2]@D2@f[1]; assert c1*c2 > 0; cD = arb(min(abs(c1), abs(c2))-1e-4)
rest = [D1@f[0]-f[1]*c1, D2@f[1]-f[2]*c2, D1.T@f[1]-f[0]*c1, D2.T@f[2]-f[1]*c2]; PhG = arb(float(np.sqrt(sum(x@x for x in rest)))+1e-3); Ph = arb(4)
print('l=%.4f khat>=%.6f int rho<=%.6f c_P<=%.4f t_P<=%.4f t_M<=%.4f t_C<=%.4f c_D>=%.5f |G Phi P|<=%.4f  t=%.0f s' % (l, lo(kl), up(r0), up(cP), up(tPP), up(tME), up(tCu), lo(cD), up(PhG), time.time()-t0), flush=True)

# ------------------------------------------------------------------ 3. averages over the wave vector; weight v=(3+8g+6g^2-g^4)/16
NM = 640; MOM = [arb(fmpq(comb(2*k, k)*sum(comb(k, j)**2*comb(2*j, j) for j in range(k+1)), 36**k)) for k in range(NM+4)]
W3 = arb('1.516386059151978 +/- 1e-12'); Vw = [arb(fmpq(*q)) for q in ((3, 16), (1, 2), (3, 8), (0, 1), (-1, 16))]; Vn = arb(fmpq(9, 8)); psum = sum(MOM[:NM], arb(0))
def average_half(P):                           # upper bound of the mean of P(g)(1-g)^(-1/2): series and tail
    r = arb(0); c = arb(1); N = 2*NM
    for k in range(N+1):
        for j, q in enumerate(P):
            if (k+j) % 2 == 0: r += c*q*MOM[(k+j)//2]
        c = c*(2*k+1)/(2*k+2)
    return r+c*sum(abs(q) for q in P)*(W3-psum)
E0 = average_half(Vw); E1 = average_half([arb(0)]+Vw); q_ = [arb(1)-Vw[0]]+[-y for y in Vw[1:]]; EW = W3; acc = arb(0)
for k, y in enumerate(q_[:-1]):
    acc += y
    if k % 2 == 0: EW -= acc*MOM[k//2]

# ------------------------------------------------------------------ 4. m(d',xi) of Lemma 6.3: exact projections on the spin of a block
def block_table(DD, XI):
    st_ = list(itertools.product((-1, 0, 1, 9), repeat=n)); val = lambda c: sum(x for x in c if x != 9); secs = {}; data = []
    for c in st_: secs.setdefault(val(c), []).append(c)
    for M in range(n+1):
        B_ = secs[M]; ix = {c: i for i, c in enumerate(B_)}; m = len(B_); C2 = [[0]*m for _ in range(m)]
        for i, c in enumerate(B_):
            C2[i][i] += 2*sum(1 for x in c if x != 9)
            for p in range(n):
                for q in range(p+1, n):
                    if 9 in (c[p], c[q]): continue
                    C2[i][i] += 2*c[p]*c[q]
                    for sg in (1, -1):
                        if abs(c[p]+sg) <= 1 and abs(c[q]-sg) <= 1: d = list(c); d[p] += sg; d[q] -= sg; C2[ix[tuple(d)]][i] += 2
        C2 = fmpq_mat(m, m, [fmpq(x) for r in C2 for x in r]); I_ = fmpq_mat(m, m, [fmpq(int(i == j)) for i in range(m) for j in range(m)]); w = fmpq_mat(m, m, [fmpq(0)]*(m*m)); chk = I_
        for j in range(n+1):
            P_ = I_
            for i in range(n+1):
                if i != j: P_ = P_*(C2-I_*fmpq(i*(i+1)))*fmpq(1, j*(j+1)-i*(i+1))
            w = w+P_*fmpq(n-j); chk = chk*(C2-I_*fmpq(j*(j+1)))
        assert all(chk[i, j] == 0 for i in range(m) for j in range(m))
        data.append((M, np.array([[float(arb(w[i, j]).mid()) for j in range(m)] for i in range(m)]), np.diag([float(sum(1 for x in c if x in (1, -1))) for c in B_])))
    return {(d, xi): max(largest(-d*Q_-3*n*w+xi*M*M*np.eye(len(w))) for M, w, Q_ in data)+1e-9 for d in DD for xi in XI}
DD = (1., 2., 3., 4., 5., 6., 7., 8., 9., 10., 11., 12., 13., 14., 16., 20., 6*n-1.); XI = (-1., 0., .25, .5, .75, 1., 1.5, 2., 3., 5.); TAB = block_table(DD, XI)
CONS = [([1, 1, 0, 0], arb(n*n)+arb(n)/6), ([1, -1, 0, 0], arb(n*n)), ([1, 0, 1, 0], arb(n*(n+1))), ([0, 1, -1, 0], arb(0)), ([0, -1, -1, 0], arb(0)), ([0, 0, 1, -n], arb(0)), ([0, 0, 0, 1], arb(n))]
CONS += [([3, 3, xi, -d], arb(3*n*n)+arb(n)/2+arb(TAB[d, xi])) for d in DD for xi in XI]
def lpmax(ob, cons):                           # upper bound of max ob.(P,r3,z2,Q): dual multipliers rounded, residuals added in balls
    A_ = np.array([[float(arb(x).mid()) for x in c] for c, _ in cons]); b_ = np.array([float(r.mid()) for _, r in cons]); o_ = [float(arb(x).mid()) for x in ob]
    r = linprog([-x for x in o_], A_, b_, bounds=[(None, None)]*2+[(0, None)]*2); assert r.status == 0, r.message
    mu = [arb(max(-float(y), 0.)) for y in r.ineqlin.marginals]; v = sum((m*rr for m, (_, rr) in zip(mu, cons)), arb(0)); big = arb(n*(n+1))
    for i in range(4):
        res = arb(ob[i])-sum((m*c[i] for m, (c, _) in zip(mu, cons)), arb(0)); v += arb(abs(res).upper() if i < 2 else max(res.upper(), arb(0)))*big
    return UB(v)
def xbounds(Pl, Pm):                           # x_+, x_-, x_x of Section 7, per pair of units
    I3 = np.eye(3); a, b = np.kron(S1, I3), np.kron(I3, S1); Zp, Zm = (a+b)@(a+b), (a-b)@(a-b); M3 = np.array([a-c for a in (-1, 0, 1) for c in (-1, 0, 1)]); keep = M3[:, None] == M3[None, :]; Hn = H9/Jm; out = []
    for A in (Zp@Hn@Zp, Zm@Hn@Zm, Zp@Hn@Zm+Zm@Hn@Zp):
        A = A*keep; A = (A+A.T)/2; ff = lambda m: max(np.linalg.eigvalsh(A-m*XY)[-1], 0)+(m*Pm if m > 0 else m*Pl); g = np.linspace(-40, 40, 81); m0 = g[int(np.argmin([ff(m) for m in g]))]
        m = float(minimize_scalar(ff, bounds=(m0-1, m0+1), method='bounded').x); out.append(arb(max(largest(A-m*XY), 0.))+arb(m)*arb(Pm if m > 0 else Pl)+arb(128*ph/Jm)+arb(1e-6))
    return out

# ------------------------------------------------------------------ 5. the chain of Sections 5 to 9 at one coupling, for d in [dlo,dhi]
CACHE = {}
def chain(lam, dlo, dhi, r):                   # T <= r lam^2
    hot = r > 0; lam = arb(lam); z = 6*n; Jp = Jh*lam*lam; tau = lam*sq(z); T = arb(r)*lam*lam; th = UB(T/Jp); go, ge = LB(Go-231*T), LB(Ge-231*T); kap = arb(fmpq(1, 1000)) if hot else arb(0); nb = 3*n*n; e_ = ee/Jh
    g_ = np.linspace(.3, 1., 701); s2 = arb(float(g_[int(np.argmax(3*n*n*np.sin(2*g_)**2-dlo*n*np.sin(g_)**2))])).sin()**2; e1 = LB(3*n*n*(4*s2*(1-s2)+cc+s2*s2*gJ/Jh)-arb(dlo)*n*s2); dd = (arb(dhi)-arb(dlo))*n*s2
    ob = [arb(3), 3*Dl, arb(0), 3*gg*n-arb(dlo)]; e2 = [(arb(t), lpmax([arb(3), 3*Dl, arb(0), 3*gg*n+(1-arb(t))*6*n*e_-arb(t)*arb(dlo)], CONS)+3*cc*n*n) for t in (.5, .6, .68, .76, .84)]
    epsb = (1+cc+2*e_+gg)*Jp; etot = 3*n*n*epsb/Jp; eta_ = 2*z*z*epsb/(2*Go); sT = th*n*(arb(3)+512*(-kap*least(Ge, Go)/T).exp()).log() if hot else arb(0)
    def local(p):
        q = sq(p); g = UB(4*tau*q/ge); q0 = least(q, 4*tau*q/go); q2 = least(q, (tPP*lam+arb('5.66')*lam*g+8*tau*q)/(2*go)); qG = least(g, (4*lam*q+4*tau*(g+q2))/(go+ge)); qG0 = least(g, 4*tau*(g+q0)/(go+ge))
        q3 = least(q, (2*tPP*lam*q+arb('11.4')*lam*qG+4*tau*(2*q2+q0))/(3*go)); d1 = least(q, (lam*z*(tME*q+4*qG)+z*4*tau*q2)/go); assert min(map(lo, (q, g, q0, q2, qG, qG0, q3, d1))) > 1e-9
        E = [nb*4*(z-1)*tPP*lam*q3*q, nb*2*(tME*lam*q*(d1+sq((z-1)*(q0*q0+qG0*qG0)))+8*lam*q*qG), nb*8*lam*q2*arb('1.415')*g]; return [UB(x/Jp) for x in E], UB(q), g, q0
    p = UB((4*tau/go)**2)
    for _ in range(60):
        er = sum(local(p)[0], arb(0)); loss = UB(etot*eta_+er+sT+dd); K = min((UB((v/t-e1+loss)/(1-t-kap)) for t, v in e2), key=lambda y: float(y.mid())); pn = UB(K*Jp/(n*Go))
        if not float(pn.mid()) < float(p.mid())*(1-1e-7): break
        p = pn
    E, q, g, q0 = local(p); er = sum(E, arb(0)); loss = UB(etot*eta_+er+sT+dd+kap*K); pg = g*g; cons = CONS+[([-x for x in ob], -(e1-loss-3*cc*n*n))]
    Pl = -lpmax([arb(-1), arb(0), arb(0), arb(0)], cons); rho = LB(Pl)/2; Pm = lo(arb(n*n)+arb(n)/12)+1e-9; kx = round(max(lo(Pl)/n**2-5e-3, 0.), 2)
    X = CACHE.get(kx) or CACHE.setdefault(kx, xbounds(kx, Pm/n**2+1e-9)); X = [UB(y*n*n) for y in X]; Ql = arb(max(0., -up(lpmax([arb(0), arb(0), arb(0), arb(-1)], cons))))
    X0, X1 = arb(1.5)*(X[0]+X[1]+X[2]), arb(1.5)*(X[0]-X[1]-X[2]); h = arb(float(sq((X0+arb(.8)*X1)/K).mid())) if K > 0 else arb(1); dD = arb(dhi)+6*n*e_
    C0 = UB(h*K+X0/h+4*er+2*dD*UB(n-arb(1.5)*Ql)); C1 = UB(X1/h); rr = C1/C0; assert rr > 0 and rr < 1
    s0 = 1+rr*arb('0.6'); Av = s0.sqrt()*(E0*(1-rr*arb('0.6')/(2*s0))+E1*rr/(2*s0)); j = lam*lam*kl; Tp = T/(1-2*arb(l)*T); A = sq(Jh/(6*kl))*C0.sqrt()*Av/2+Tp/(6*j)*EW
    supa = 2*arb(l)*lam**2*(8*n*r0)**2; ea = supa*(Vn*(3*Tp+2*sq(Tp*Tp+6*j*Jp*C0))/(8*j*kl)+Tp/(2*j*kl))
    sO = arb(n)*arb('1.0001') if hot else sq(arb(n*(n+1))/2); D = dD*Jp; cT = sq(n)*cP*tau*sq(1+n*p)+n*cP*tau*q+D*n; n32 = n*sq(n)
    parts = [2*sq(n)*sO*r0*sq(4*n*(p+pg)+n*(n-1)*(tCu*p+16*q*g+4*pg)), 2*n32*sO*(tau*(IRb+cP*q*IRalp)+D*IRalp), (2*n32 if hot else 2*n*sq(1+n*p))*cT*IRal, arb(2*n*n*(n-1))*(q0+p)*IRa, arb(2*n*n)*g*IRa]
    parts = [UB(y/(sq(2)*kl)) for y in parts]; c = 2 if hot else 1; se = sum(parts, arb(0)); F = LB(rho-A-c*Vn*se-ea); m1 = sq(2)*kl*F/(c*4*n*r0*arb('1.0001')); a = LB(cD*sq(2)*m1-n*(Ph*(q0+g)+PhG*g)); foreign = UB((2*n*(q0+2*g))**2)
    return dict(F=F, a=a, foreign=foreign, rho=rho, A=A, e=c*Vn*se, ea=ea, parts=parts, E=[x/e1 for x in E], K=K/e1, p=p, C0=C0, r=rr, eta=eta_, sT=sT, e1=e1, q=q, g=g, q0=q0, x=X)

def window(v1, v2):                            # v=(V_c-V)/lam^2 in [v1,v2]  ->  interval of d, formula (3.5)
    s_ = arb(V)/(arb(TP)**2+arb(V)**2).sqrt(); s_ = ball(s_.mid(), 2e-6); return lo((s_*arb(v1)-6*n*ee)/Jh), up((s_*arb(v2)-6*n*ee)/Jh)
def run(inv, r, v1, v2, want):
    if v2/inv**2 >= EPS: refuse('V_c-V up to %.2e lies outside the range %.1e covered by the pads' % (v2/inv**2, EPS))
    d1, d2 = window(v1, v2); cells = int(np.ceil((d2-d1)/.05)); gr = np.linspace(d1, d2, cells+1); R = [chain(fmpq(1, inv), gr[k], gr[k+1], r) for k in range(cells)]
    k = min(range(cells), key=lambda i: lo(R[i]['F'])); F, a = lo(R[k]['F']), min(lo(x['a']) for x in R); w = R[k]; m = lambda x: float(x.mid())
    print('lambda=1/%d T<=%g lambda^2 v in [%g,%g] (d in [%.4f,%.4f], %d cells): min F=%.4f at d=%.2f, min a=%.4f, other pairs<=%.2e  t=%.0f s' % (inv, r, v1, v2, d1, d2, cells, F, gr[k], a, max(up(x['foreign']) for x in R), time.time()-t0))
    print('   there: rho=%.3f A=%.3f overlap=%.3f parts %s e_a=%.4f | E/e_1=%s K/e_1=%.3f p=%.2e C_0=%.0f r=%.3f eta=%.1e s_T=%.3f e_1=%.2f' % (m(w['rho']), m(w['A']), m(w['e']), ' '.join('%.4f' % m(x) for x in w['parts']), m(w['ea']), ' '.join('%.4f' % m(x) for x in w['E']), m(w['K']), m(w['p']), m(w['C0']), m(w['r']), m(w['eta']), m(w['sT']), m(w['e1'])), flush=True)
    if not F > 0: refuse('F=%.4f is not positive: no order is proved for this input' % F)
    if not a > want: refuse('a=%.4f is not above %g' % (a, want))

if arg.case:
    i, r, v1, v2 = arg.case; run(int(i), float(r), float(v1), float(v2), 0.); print('RESULT program A: this case is proved')
else:
    for inv, r, want in ((1500, 0, .30), (2000, 0, .49), (4000, 0, .66), (2000, .25, .06), (2500, .25, .13), (4000, .25, .21), (3000, .5, .08)): run(inv, r, 9., 18., want)
    print('RESULT program A: all 7 cases proved')
