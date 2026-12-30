# a2: second method for the same rates. (a) the exact formula for 1s2p^2 2D and the identities behind it, by quadrature with 30 digits; (b) all terms of 1s2l2l'
# by second quantisation on strings of 28 spin orbitals (no Slater-Condon rules, no 3j symbols), radial integrals with mpmath.coulombf.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np, math, itertools
from mpmath import mp, mpf, coulombf, sqrt, exp, atan, pi, quad, inf
mp.dps = 30
k = sqrt(mpf(1)/2)
F = lambda r: sqrt(2/(pi*k))*coulombf(2, -1/k, k*r)                 # r times the energy-normalised radial function, l = 2, energy 1/4
I2 = lambda a: 12*sqrt(2)/sqrt(1-exp(-2*sqrt(2)*pi))/(mpf(a)**2+mpf(1)/2)**3*exp(-2*sqrt(2)*atan(1/(sqrt(2)*a)))
pts = [0, 1, 3, 6, 10, 15, 22, 30, 45, 70, 110, 160]
I = lambda n, a: quad(lambda r: r**n*exp(-a*r)*F(r), pts)
half, two = mpf(1)/2, mpf(2)
print("identities: %.1e %.1e %.1e %.1e %.1e" % tuple(float(abs(x)) for x in (I(2, half)-I2(half), I(2, two)-I2(two), I(0, half)-3*I(2, half)/16, I(0, two)+3*I(1, two)/2-9*I(2, two)/8, I(3, two)-20*I(2, two)/9)))
R1 = mpf(128)*sqrt(2)/19683*(216*exp(-2*sqrt(2)*atan(sqrt(2)))-17*exp(-2*sqrt(2)*atan(1/(2*sqrt(2)))))/sqrt(1-exp(-2*sqrt(2)*pi))
Y = lambda r: (24/mpf(1.5)**5*(1-exp(-1.5*r)*(1+1.5*r+(1.5*r)**2/2+(1.5*r)**3/6+(1.5*r)**4/24))/r**2+r*exp(-1.5*r)*(r/1.5+1/mpf(1.5)**2))/sqrt(6)
direct = quad(lambda r: Y(r)*exp(-r/2)*r/(2*sqrt(6))*F(r)*r, [mpf(10)**-8]+pts[1:])
GA = 4*pi/15*R1**2; GX = (mpf(2)/3)**8
print("R1 = %s  direct integral minus formula %.1e" % (mp.nstr(R1, 18), float(abs(direct-R1)))); print("GA(2D) = %s  GX(2D) = %s  theta* = %s  Z* = %s" % (mp.nstr(GA, 12), mp.nstr(GX, 12), mp.nstr(GA/GX, 12), mp.nstr((GA/GX)**(mpf(1)/4)*mpf("137.035999")**(mpf(3)/4), 9)))
print("w_s = 5/8+34/81-16/729 = %.10f = 5965/5832 %.10f; w_p = 5/8+118/243-112/6561 = %.10f = 57397/52488 %.10f" % (5/8+34/81-16/729, 5965/5832, 5/8+118/243-112/6561, 57397/52488))
# (b)
mp.dps = 18
x, w = np.polynomial.legendre.leggauss(12)
ed = np.concatenate([[0], np.geomspace(0.02, 55., 34)])
r = np.concatenate([(b-a)/2*x+(a+b)/2 for a, b in zip(ed[:-1], ed[1:])]); ww = np.concatenate([(b-a)/2*w for a, b in zip(ed[:-1], ed[1:])])
kk = 1/math.sqrt(2)
rad = {0: 2*np.exp(-r), 1: np.exp(-r/2)*(1-r/2)/math.sqrt(2), 2: np.exp(-r/2)*r/(2*math.sqrt(6))}
for l in range(3): rad[3+l] = np.array([float(coulombf(l, -1/mpf(kk), mpf(kk)*mpf(float(t)))) for t in r])/r*math.sqrt(2/(math.pi*kk))
ell = {0: 0, 1: 0, 2: 1, 3: 0, 4: 1, 5: 2}
# spatial orbitals (radial index, l, m)
orb = [(n, ell[n], m) for n in range(6) for m in range(-ell[n], ell[n]+1)]
P = np.minimum.outer(r, r); G = np.maximum.outer(r, r)
def Rk(K, a, b, c, d, cache={}):
    key = (K, a, b, c, d)
    if key not in cache:
        f = rad[a]*rad[c]*r*r*ww; g = rad[b]*rad[d]*r*r*ww
        cache[key] = float(f@((P/G)**K/G)@g)      # kink on the diagonal: error checked against K1
    return cache[key]
# angular integrals by quadrature over the sphere (no 3j symbols)
xc, wc = np.polynomial.legendre.leggauss(12); th = np.arccos(xc)
def Pl(l, m, c):
    s = np.sqrt(1-c*c)
    T = {(0,0): 1+0*c, (1,0): c, (1,1): -s, (2,0): (3*c*c-1)/2, (2,1): -3*c*s, (2,2): 3*s*s, (3,0): (5*c**3-3*c)/2, (3,1): -1.5*(5*c*c-1)*s, (3,2): 15*c*s*s, (3,3): -15*s**3}
    if m < 0: return (-1)**m*math.factorial(l+m)/math.factorial(l-m)*T[(l, -m)]
    return T[(l, m)]
def Th(l, m): return math.sqrt((2*l+1)/2*math.factorial(l-m)/math.factorial(l+m))*Pl(l, m, xc)
def ang(l1, m1, K, q, l2, m2):    # sqrt(4 pi/(2K+1)) int conj(Y_l1m1) Y_Kq Y_l2m2
    return 0. if m1 != q+m2 else math.sqrt(2/(2*K+1))*float(np.sum(wc*Th(l1, m1)*Th(K, q)*Th(l2, m2)))
def V(a, b, c, d):                # <a(1) b(2)| 1/r12 |c(1) d(2)>
    (na, la, ma), (nb, lb, mb), (nc, lc, mc), (nd, ld, md) = orb[a], orb[b], orb[c], orb[d]
    q = ma-mc
    if ma+mb != mc+md: return 0.
    s = 0.
    for K in range(0, 4):
        if abs(q) > K: continue
        A = ang(la, ma, K, q, lc, mc)*(-1)**q*ang(lb, mb, K, -q, ld, md)
        if abs(A) > 1e-13: s += A*Rk(K, na, nb, nc, nd)
    return s
nso = 2*len(orb)                  # so = 2*spatial + spin
Vc = {}
def Vs(a, b, c, d):
    if a % 2 != c % 2 or b % 2 != d % 2: return 0.
    t = (a//2, b//2, c//2, d//2)
    if t not in Vc: Vc[t] = V(*t)
    return Vc[t]
def ann(st, i):
    if i not in st: return 0, None
    p = st.index(i); return (-1)**p, st[:p]+st[p+1:]
def cre(st, i):
    if i in st: return 0, None
    p = sum(1 for z in st if z < i); return (-1)**p, st[:p]+(i,)+st[p:]
def Wop(st, targets):             # 1/2 sum V(ab,cd) a+ b+ d c |st>, keep the target strings only
    out = {}
    for c, d in itertools.permutations(st, 2):
        s1, t = ann(st, c); s2, t = ann(t, d)
        for a in range(nso):
            for b in range(nso):
                if a == b or a in t or b in t: continue
                if tuple(sorted(t+(a, b))) not in targets: continue
                v = Vs(a, b, c, d)
                if v == 0: continue
                s3, u = cre(t, b); s4, u = cre(u, a)
                out[u] = out.get(u, 0.)+0.5*s1*s2*s3*s4*v
    return out
sp = {o: i for i, o in enumerate(orb)}
core = [0, 1]; L = [2*sp[(1, 0, 0)]+s for s in (0, 1)]+[2*sp[(2, 1, m)]+s for m in (-1, 0, 1) for s in (0, 1)]
E = [2*i+s for i, o in enumerate(orb) if o[0] >= 3 for s in (0, 1)]
lev = [tuple(sorted((c, a, b))) for c in core for a, b in itertools.combinations(L, 2)]
fA = set(tuple(sorted((0, 1, e))) for e in E); fR = [(0, 1, a) for a in L]
tl = set(lev); ix = {s: i for i, s in enumerate(lev)}; ia = {s: i for i, s in enumerate(sorted(fA))}
Wm = np.zeros((len(lev),)*2); Am = np.zeros((len(ia), len(lev)))
for s in lev:
    for u, v in Wop(s, tl | fA).items():
        if u in ix: Wm[ix[u], ix[s]] += v
        else: Am[ia[u], ix[s]] += v
x12 = float(np.sum(ww*rad[0]*rad[2]*r**3))
Rm = np.zeros((3*len(fR), len(lev)))
for s in lev:
    for j, f in enumerate(fR):
        for qi, m in enumerate((-1, 0, 1)):
            for c in s:
                for a in range(nso):
                    if a % 2 != c % 2 or orb[a//2][0] != 0 or orb[c//2] != (2, 1, m): continue
                    s1, t = ann(s, c); s2, u = cre(t, a) if t is not None else (0, None)
                    if u == f: Rm[3*j+qi, ix[s]] += s1*s2*x12/math.sqrt(3)
e, U = np.linalg.eigh((Wm+Wm.T)/2)
gA = 2*math.pi*np.sum((Am@U)**2, 0); gR = 4/3*(3/8)**3*np.sum((Rm@U)**2, 0)
i = 0
print("(b) dimension", len(lev))
while i < len(e):
    j = i
    while j < len(e) and e[j]-e[i] < 1e-6: j += 1
    print("N3 w=%.6f dim=%d GA=%.6e GX=%.6e" % (e[i], j-i, gA[i:j].mean(), gR[i:j].mean())); i = j
rss(100); print("RESULT a2 done")
