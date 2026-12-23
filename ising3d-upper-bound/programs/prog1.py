#!/usr/bin/env python3
"""Program 1: checks the certificate with integers, rational numbers and ball arithmetic.
usage: prog1.py cert.txt P/Q        (P/Q = r = exp(2K); it must be the value in the certificate)
exit code 0 and VERIFIED only if every condition of Theorem 4.1 of the paper holds.
needs numpy and python-flint. Memory about 500 MB."""
import sys, time, itertools, hashlib
from fractions import Fraction
import numpy as np
from flint import arb, acb, ctx, fmpq
t0 = time.time()
def refuse(why):
    print('RESULT program1 %s : REFUSED (%s)' % (sys.argv[2], why)); sys.exit(1)
CL = [(0,0,0),(1,0,0),(1,1,0),(2,0,0),(1,1,1),(2,1,0),(3,0,0),(2,1,1),(2,2,0),(3,1,0),(4,0,0)]
KIND = ['site', 'diagonal', 'bond', 'shifted diagonal']
TH = [lambda v: (-v[0],v[1],v[2]), lambda v: (v[1],v[0],v[2]), lambda v: (1-v[0],v[1],v[2]), lambda v: (v[1]+1,v[0]-1,v[2])]
SIDE = [lambda v: v[0], lambda v: v[0]-v[1], lambda v: 2*v[0]-1, lambda v: v[0]-v[1]-1]
# ---- the ball B: 7 inner sites, 18 shell sites; orbits of the 2^18 shell patterns
SH = [v for v in itertools.product(range(-2,3), repeat=3) if sum(map(abs,v)) == 2]
IN = [(0,0,0),(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
SI = {v: i for i, v in enumerate(SH)}; NI = {v: i for i, v in enumerate(IN)}; BALL = set(IN+SH)
GP = [(p,e) for p in itertools.permutations(range(3)) for e in itertools.product((1,-1), repeat=3)]
act = lambda g, v: tuple(g[1][i]*v[g[0][i]] for i in range(3))
adj = lambda a, b: sum(abs(a[k]-b[k]) for k in range(3)) == 1
# ---- 1. reading, with all formal conditions
raw = open(sys.argv[1],'rb').read(); sha = hashlib.sha256(raw).hexdigest(); ln = raw.decode().split('\n')
print('certificate sha256', sha)
try:
    if ln[0] != 'ISING3D-UPPER-CERTIFICATE 1': refuse('header')
    P, Q, SCB, ns, nb = map(int, ln[1].split())
    if SCB != 34 or not P > Q > 0: refuse('header')
    if Fraction(sys.argv[2]) != Fraction(P,Q) or sys.argv[2] != '%d/%d' % (P,Q): refuse('r differs from the value asked for')
    c = []; pairs = []; sets = []; blocks = []; pos = 2
    for x in CL:
        a = list(map(int, ln[pos].split())); pos += 1; u, w = tuple(a[4:7]), tuple(a[7:10])
        if tuple(a[:3]) != x or len(a) != 10: refuse('class list')
        if tuple(sorted((abs(p-q) for p, q in zip(u,w)), reverse=True)) != x or not {u,w} <= BALL: refuse('pair')
        c.append(a[3]); pairs.append((u,w))
    for _ in range(ns):
        a = list(map(int, ln[pos].split())); pos += 1; S = [tuple(a[2+3*i:5+3*i]) for i in range(a[0])]
        if len(a) != 2+3*a[0] or len(set(S)) != len(S) or a[0] % 2 or not set(S) <= BALL: refuse('set')
        sets.append((S,a[1]))
    seen = set(); geo = {}
    for _ in range(nb):
        k, nf, nr, s, nv = map(int, ln[pos].split()); a = list(map(int, ln[pos+1].split())); T = [tuple(a[3*i:3*i+3]) for i in range(nf+nr)]; F, R = T[:nf], T[nf:]; L = [TH[k](v) for v in R]
        if len(a) != 3*(nf+nr) or not 0 <= k <= 3 or not 0 <= s < 1 << nf or (k,s) in seen or geo.setdefault(k,(F,R,L)) != (F,R,L): refuse('block head')
        if any(SIDE[k](v) != 0 for v in F) or len({SIDE[k](v) > 0 for v in R}) != 1 or any(SIDE[k](v) == 0 for v in R) or len(set(F+R+L)) != nf+2*nr or not set(F+R+L) <= BALL: refuse('block sites')
        V = np.array([ln[pos+2+i].split() for i in range(nv)], dtype=np.int64); pos += 2+nv; seen.add((k,s))
        if V.shape != (nv, 1 << nr): refuse('block size')
        if float(np.abs(V).astype(float).sum(0).max())*float(np.abs(V).max()) >= 2.**52: refuse('block entries too large')
        blocks.append((k,s,V.astype(float)))
    if ln[pos:] != ['END','']: refuse('end mark')
except (ValueError, IndexError, UnicodeDecodeError): refuse('format')
def shape(S):
    b = None
    for g in GP:
        T = sorted(act(g,v) for v in S); u = tuple(tuple(v[i]-T[0][i] for i in range(3)) for v in T); b = u if b is None or u < b else b
    return b
cls = {}
for S, v in sets: k = shape(S); cls[k] = cls.get(k,0)+v
if any(cls.values()): refuse('a class of congruent sets has nonzero sum')
print('format good: %d sets in %d classes with sum 0; blocks %s; vectors %d' % (ns, len(cls), ', '.join('%s %d' % (KIND[k], sum(b[0] == k for b in blocks)) for k in range(4)), sum(len(b[2]) for b in blocks)), flush=True)
# ---- 2. f(k) = sum_x c_x average over permutations of prod cos(k_i x_i) > 0 (balls; second order Taylor bound on boxes k1 >= k2 >= k3)
ctx.prec = 80; SC = 1 << 34
terms = {}
for x, ci in zip(CL,c):
    for p in itertools.permutations(x): terms[p] = terms.get(p,0)+ci
terms = [(arb(ci)/(6*SC), n) for n, ci in terms.items() if ci]; L2 = sum((abs(a)*sum(n)**2 for a, n in terms), arb(0))/2; tr = {}
def trig(m, e): # cos(n k), -n sin(n k) at k = pi m / 2^e
    if (m,e) not in tr: tr[m,e] = ([arb.cos_pi_fmpq(fmpq(n*m,1<<e)) for n in range(5)], [-n*arb.sin_pi_fmpq(fmpq(n*m,1<<e)) for n in range(5)])
    return tr[m,e]
stack = [(2*a+1,2*b+1,2*d+1,5) for a in range(16) for b in range(a+1) for d in range(b+1)]; nbox = 0
while stack:
    m1, m2, m3, e = stack.pop(); nbox += 1; (C1,S1), (C2,S2), (C3,S3) = trig(m1,e), trig(m2,e), trig(m3,e); h = arb.pi()/(1 << e); v = g1 = g2 = g3 = arb(0)
    for a, (n1,n2,n3) in terms:
        t = a*C1[n1]; w = C2[n2]*C3[n3]; v += t*w; g1 += a*S1[n1]*w; g2 += t*S2[n2]*C3[n3]; g3 += t*C2[n2]*S3[n3]
    if v - (abs(g1)+abs(g2)+abs(g3))*h - L2*h*h > 0: continue
    if e > 14 or not v > 0: refuse('f is not shown to be nonnegative')
    stack += [(2*m1+a,2*m2+b,2*m3+d,e+1) for a in (-1,1) for b in (-1,1) for d in (-1,1)]
print('f > 0 on the torus: %d boxes, f(0) = %.6f  (%.0fs)' % (nbox, sum(c)/SC, time.time()-t0), flush=True)
# ---- 3. J(x) = int_0^oo prod e^{-2s} I_{x_i}(2s) ds: s <= 49 directly, s = u^-2 up to s = 2^68, the rest lies between 0 and 16 (4 pi)^(-3/2) 2^-34
ctx.prec = 100; TOL = arb(2)**-46; fac = [1,1,2,6,24]
def Bes0(n, z): return (z/2)**n*(z*z/4).hypgeom_0f1(acb(n+1), regularized=True)*(-z).exp()
def Bes1(n, z): return (z/2)**n/fac[n]*(-2*z).hypgeom_1f1(acb(n)+acb(1)/2, acb(2*n+1))
def Jball(x):
    r = arb(0); e = [arb(v) for v in (0,.5,2,5,12,25,49)]; o = dict(rel_tol=TOL, abs_tol=TOL, eval_limit=30000)
    for i in range(6): r += acb.integral(lambda s, _: Bes0(x[0],2*s)*Bes0(x[1],2*s)*Bes0(x[2],2*s), acb(e[i]), acb(e[i+1]), **o).real
    e = [arb(2)**-34]+[arb(2)**-k for k in range(30,2,-3)]+[arb(1)/7]
    for i in range(len(e)-1): r += acb.integral(lambda u, _: 2/u**3*Bes1(x[0],2/u**2)*Bes1(x[1],2/u**2)*Bes1(x[2],2/u**2), acb(e[i]), acb(e[i+1]), **o).real
    t = 16*(4*arb.pi())**(arb(-3)/2)*arb(2)**-34; return r+arb(t.mid()/2, t.upper())
J = [Jball(x) for x in CL]; cJ = sum((ci*j for ci, j in zip(c,J)), arb(0)); U = int(float(cJ.upper()))+2
if not cJ < U: refuse('Green integrals')
print('J(0) = %s, 6(J(0)-J(e1))-1 = %s, U = %.12f  (%.0fs)' % (J[0].str(12), (6*(J[0]-J[1])-1).str(3), U/SC, time.time()-t0), flush=True)
# ---- 4. for every orbit: the sum of T r^(H/2) over inner spins and orbit as a polynomial in r with integer coefficients
N18 = 1 << 18; cf = np.arange(N18); sp = [(2*((cf>>i)&1)-1).astype(np.int64) for i in range(18)]; rep = cf.copy()
for g in GP:
    im = np.zeros_like(cf)
    for i, v in enumerate(SH): im |= ((cf>>i)&1) << SI[act(g,v)]
    rep = np.minimum(rep, np.minimum(im, N18-1-im))
UR, orb = np.unique(rep, return_inverse=True); orb = orb.ravel().astype(np.int64); no = len(UR)
Hs = [sum(sp[SI[w]] for w in SH if adj(w,a)) for a in IN[1:]]     # field of the shell on the six neighbours of 0
OFF, NL, LIM = 24, 52, 2.**52; C = np.zeros(no*NL); Ca = np.zeros(no*NL); Zp = np.zeros(no*NL)
def put(key, val):
    global C, Ca
    C += np.bincount(key, val, no*NL); Ca += np.bincount(key, np.abs(val), no*NL)
tot = {}
def add(S, v): S = tuple(sorted(S)); tot[S] = tot.get(S,0)+v
for S, v in sets: add(S,v)
for i in range(1,11): add(pairs[i], -c[i]-(2*U if i == 1 else 0))
wA = {}
for S, v in tot.items():
    A = sum(1 << NI[a] for a in S if a in NI); b = sum(1 << SI[a] for a in S if a in SI); wA.setdefault(A, np.zeros(N18))[b] += v
def products(z): # sum_b z(b) prod_{i in b} s_i for every pattern s
    z = z.reshape([2]*18)
    for ax in range(18): a = np.take(z,0,ax); b = np.take(z,1,ax); z = np.stack([a-b,a+b],ax)
    return z.ravel()
tA = {A: products(z) for A, z in wA.items()}
if sum(abs(v) for v in tot.values())+abs(c[0]) >= LIM: refuse('numbers too large')
small = {}
for k, s, V in blocks:
    G = V.T@V; F, R, L = geo[k]
    if k < 2: # both sides together contain the whole ball
        d = len(R); a = np.arange(1 << d); q = {}
        for i, v in enumerate(R): q[v] = np.repeat((a>>i)&1, 1 << d); q[L[i]] = np.tile((a>>i)&1, 1 << d)
        for i, v in enumerate(F): q[v] = np.full(1 << 2*d, (s>>i)&1)
        if set(q) != BALL: refuse('block does not cover the ball')
        b = sum(q[v].astype(np.int64) << i for i, v in enumerate(SH)); z = lambda v: 2*q[v]-1; e = np.zeros(1 << 2*d, np.int64)
        for a_ in IN[1:]: e += z(a_)*z((0,0,0))+sum(z(a_)*z(w) for w in SH if adj(w,a_))
        assert (e % 2 == 0).all(); put(orb[b]*NL+e//2+OFF, G.ravel())
    else: small.setdefault(k,{})[s] = G
for t in range(128):
    si = {v: (t>>i)&1 for i, v in enumerate(IN)}; sg = lambda v: 2*si[v]-1; h = np.zeros(N18, np.int64)
    for j in range(6): h += sg(IN[j+1])*(sg(IN[0])+Hs[j])
    T = np.full(N18, float(-c[0])); bit = lambda v: si[v]+np.zeros(N18,np.int64) if v in si else (cf>>SI[v])&1
    for A, z in tA.items(): T += (-1 if bin(A & ~t & 127).count('1') & 1 else 1)*z
    for k, Gs in small.items():
        F, R, L = geo[k]; D = 1 << len(R); tab = np.zeros((1 << len(F),D,D)); idx = lambda W: sum((bit(v) << i for i, v in enumerate(W)), np.zeros(N18,np.int64))
        for s, G in Gs.items(): tab[s] = G
        val = tab[idx(F),idx(R),idx(L)]
        if k == 2: # weight prod exp(-K a a') over the bonds that cross the plane, times r^(1/2)
            x = sum((2*bit(v)-1)*(2*bit(w)-1) for v, w in zip(R,L) if adj(v,w)); assert ((h-x+1) % 2 == 0).all(); put(orb*NL+(h-x+1)//2+OFF, val)
        else: T += val
    put(orb*NL+h//2+OFF, T); Zp += np.bincount(orb*NL+h//2+OFF, minlength=no*NL)
if Ca.max() >= LIM or (C != np.round(C)).any(): refuse('numbers too large') # all partial sums are integers below 2^52, so C is exact
C = C.reshape(no,NL); Zp = Zp.reshape(no,NL); c0 = Fraction(2*(P*P+Q*Q), P*P-Q*Q); pw = [P**l*Q**(NL-1-l) for l in range(NL)]
mx = max(Fraction(sum(int(v)*w for v, w in zip(C[o],pw) if v), sum(int(v)*w for v, w in zip(Zp[o],pw) if v)) for o in range(no)); mx = (mx+c0*U)/SC
K1 = (arb(P)/Q).log()/2; d = int(float(K1)*1e7)+1; assert K1 < arb(d)/10**7
print('RESULT program1 r=%d/%d K=%s < %.7f orbits %d max R %.9f : %s  (%.0fs)' % (P, Q, K1.str(12,radius=False), d/1e7, no, float(mx), 'VERIFIED' if mx < 0 else 'REFUSED (max R is not negative)', time.time()-t0)); sys.exit(0 if mx < 0 else 1)
