# PROGRAM 1: certified numbers for a beam of atoms in the field of an explicit current loop (Sections 3 to 5 of the paper).
# usage: python3 -I -B loop1.py H | Huniform | 107Ag | 109Ag | controls
# Field: interval arithmetic (numpy, every operation widened outward by one unit in the last place), Taylor jets of order 5 at the centres of the cells, transported to the cells.
# Chain of estimates: only sums, products, quotients and square roots of non-negative upper bounds; relative rounding error < 1e-10, a factor 1+1e-9 is added.
import math, os, resource, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from guard import guard
if __name__ == '__main__': guard()
import numpy as np
np.seterr(all='ignore')
dn = lambda x: np.nextafter(x, -np.inf); upw = lambda x: np.nextafter(x, np.inf)
class Refuse(Exception): pass
# ---------------------------------------------------------------- jets: arrays (n, N) of lower and upper ends of Taylor coefficients, orders 5 (centres) and 3 (boxes)
class Tab:
    def __init__(s, p):
        s.p = p; s.E = [(i, j, t-i-j) for t in range(p+1) for i in range(t, -1, -1) for j in range(t-i, -1, -1)]; s.I = {e: n for n, e in enumerate(s.E)}; s.n = len(s.E)
        s.PA, s.PB, s.PC = map(np.array, zip(*[(s.I[a], s.I[b], s.I[tuple(u+v for u, v in zip(a, b))]) for a in s.E for b in s.E if sum(a)+sum(b) <= p])); s.fac = np.array([math.factorial(e[0])*math.factorial(e[1])*math.factorial(e[2]) for e in s.E], float)
        s.M = np.zeros((s.n, len(s.PC))); s.M[s.PC, np.arange(len(s.PC))] = 1.0; s.rec = [(s.PA[k], s.PB[k]) for k in [np.flatnonzero((s.PC == n) & (s.PA > 0) & (s.PB > 0)) for n in range(s.n)]]
T5, T3 = Tab(5), Tab(3)
def imul(al, ah, bl, bh):
    p = np.stack([al*bl, al*bh, ah*bl, ah*bh]); return dn(p.min(0)), upw(p.max(0))
def rsum(l, h, M=None):                                         # sums of at most 462 terms with a safe rounding allowance
    m = np.maximum(abs(l), abs(h))
    if M is None: e = 2e-13*m.sum(0); return l.sum(0)-e-5e-324, h.sum(0)+e+5e-324
    e = 2e-13*(M@m); return M@l-e-5e-324, M@h+e+5e-324
class J:
    def __init__(s, T, l, h): s.T, s.l, s.h = T, l, h
    @staticmethod
    def var(T, lo, hi, axis):
        l = np.zeros((T.n,)+lo.shape); h = l.copy(); l[0], h[0] = lo, hi; e = [0, 0, 0]; e[axis] = 1; l[T.I[tuple(e)]] = h[T.I[tuple(e)]] = 1.0; return J(T, l, h)
    def __add__(s, o):
        if isinstance(o, J): return J(s.T, dn(s.l+o.l), upw(s.h+o.h))
        l, h = s.l.copy(), s.h.copy(); l[0] = dn(l[0]+o); h[0] = upw(h[0]+o); return J(s.T, l, h)
    def __neg__(s): return J(s.T, -s.h, -s.l)
    def __sub__(s, o): return s+(-o)
    def __mul__(s, o):
        if isinstance(o, J): return J(s.T, *rsum(*imul(s.l[s.T.PA], s.h[s.T.PA], o.l[s.T.PB], o.h[s.T.PB]), s.T.M))
        a, b = s.l*o, s.h*o; return J(s.T, dn(np.minimum(a, b)), upw(np.maximum(a, b)))
    def sqrt(s):
        if not (s.l[0] > 0).all(): raise Refuse('square root of an interval that contains zero (zero of the field, or wire, in the region)')
        l, h = np.zeros_like(s.l), np.zeros_like(s.h); l[0], h[0] = dn(np.sqrt(s.l[0])), upw(np.sqrt(s.h[0])); il, ih = dn(.5/h[0]), upw(.5/l[0])
        for n in range(1, s.T.n):
            a, b = s.T.rec[n]; gl, gh = s.l[n], s.h[n]
            if len(a): pl, ph = rsum(*imul(l[a], h[a], l[b], h[b])); gl, gh = dn(gl-ph), upw(gh-pl)
            l[n], h[n] = imul(gl, gh, il, ih)
        return J(s.T, l, h)
    def inv(s):
        if not (s.l[0] > 0).all(): raise Refuse('division by an interval that contains zero')
        l, h = np.zeros_like(s.l), np.zeros_like(s.h); l[0], h[0] = dn(1/s.h[0]), upw(1/s.l[0])
        for n in range(1, s.T.n):
            a, b = s.T.rec[n]; gl, gh = imul(s.l[n], s.h[n], l[0], h[0])
            if len(a): pl, ph = rsum(*imul(s.l[a], s.h[a], l[b], h[b])); gl, gh = dn(gl+pl), upw(gh+ph)
            l[n], h[n] = imul(-gh, -gl, l[0], h[0])
        return J(s.T, l, h)
    def d(s, *ax):                                              # derivative (interval) with respect to the listed axes
        e = [0, 0, 0]
        for a in ax: e[a] += 1
        n = s.T.I[tuple(e)]; return dn(s.l[n]*s.T.fac[n]), upw(s.h[n]*s.T.fac[n])
def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(a, b): return [a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]]
def loop_field(lo, hi, L):
    """thin rectangular loop, corners (+-a,0,0), (+-a,Lam,0), current +y at x = +a; mm, tesla, k = mu0 I/(4 pi) in T mm.  Jets of order 3 over the boxes [lo,hi]:
       jets of order 5 at the centres, transported, remainder |D^6 B| <= k 7! sum over the sides of int ds/r^8 <= k 7! 0.982 sum dist^-7"""
    a, Lam = L['a'], L['Lam']; c0 = (lo+hi)/2; rad = upw(np.maximum(hi-c0, c0-lo)); X = [J.var(T5, c0[i], c0[i], i) for i in range(3)]; x, y, z = X; y2 = y+(-Lam); ya, yb = lo[1], hi[1]; B = [None]*3
    for sx in (1, -1):                                           # long sides at x = sx a, current sx along y: B = k sx (e_y x r) F, F = [s/(R d^2)] at the two ends
        X1 = x+(-sx*a); d2 = X1*X1+z*z; R1 = (d2+y*y).sqrt(); R2 = (d2+y2*y2).sqrt(); m1 = np.where(c0[1] < 0, -1.0, 1.0)
        A1 = J(T5, np.where(m1 > 0, y.l, -y.h), np.where(m1 > 0, y.h, -y.l)); E1 = (R1*(R1+A1)).inv(); E2 = (R2*(R2-y2)).inv(); D = d2.inv()*2.0
        # F = E1-E2 for y < 0 (E1 belongs to the NEAR end), F = 2/d^2-E1-E2 for 0 < y < Lam (formula (3.1) of the paper)
        F = J(T5, np.where(m1 > 0, dn(dn(D.l-E1.h)-E2.h), dn(E1.l-E2.h)), np.where(m1 > 0, upw(upw(D.h-E1.l)-E2.l), upw(E1.h-E2.l)))*float(sx)
        t = [z*F, None, -(X1*F)]; B[0] = t[0] if B[0] is None else B[0]+t[0]; B[2] = t[2] if B[2] is None else B[2]+t[2]
    for Y0, sg in ((y, -1), (y2, 1)):                            # short sides at y = 0 (current along +x) and y = Lam (current along -x); |x| < a
        d2 = Y0*Y0+z*z; Rm, Rp = ((x+(-a))*(x+(-a))+d2).sqrt(), ((x+a)*(x+a)+d2).sqrt(); D = d2.inv(); F = D*2.0-(Rm*(Rm-(x+(-a)))).inv()-(Rp*(Rp+(x+a))).inv(); F = F*float(-sg)
        t1, t2 = -(z*F), Y0*F; B[1] = t1 if B[1] is None else B[1]+t1; B[2] = B[2]+t2
    S6 = 4*wire_distance(lo, hi, L)**-7.0
    S6 = 5040*.982*S6*(1+1e-9)
    if 'extra' in L: B[2] = B[2]+L['extra']/L['k']
    return [q*L['k'] for q in B], rad, S6*L['k']
def transport(q, rad, rem):
    """enclosure on the box of the Taylor coefficients of order <= 3 from order 5 at the centre; rem[j] = bound of what the orders >= 6 contribute to a j-th derivative"""
    pw = np.stack([rad[0]**e[0]*rad[1]**e[1]*rad[2]**e[2] for e in T5.E])*(1+1e-12); l, h = np.zeros((T3.n,)+rad[0].shape), np.zeros((T3.n,)+rad[0].shape); am = np.maximum(abs(q.l), abs(q.h))
    for n, g in enumerate(T3.E):
        v = rem[sum(g)]/T3.fac[n]
        for m, e in enumerate(T5.E):
            if m != T5.I[g] and all(p >= r for p, r in zip(e, g)): v = v+math.comb(e[0], g[0])*math.comb(e[1], g[1])*math.comb(e[2], g[2])*am[m]*pw[T5.I[tuple(p-r for p, r in zip(e, g))]]
        v = v*(1+1e-9); l[n], h[n] = dn(q.l[T5.I[g]]-v), upw(q.h[T5.I[g]]+v)
    return J(T3, l, h)
MULT = np.array([math.factorial(sum(e)) for e in T5.E], float)*T5.fac                          # |D^m f|_HS^2 = sum m!/alpha! |d^alpha f|^2 = sum m! alpha! c^2
def enclose(lo, hi, L):
    """B, |B|, n = B/|B| on the boxes (jets of order 3).  Orders >= 6 of |B| and n: Cauchy estimate on complex lines x0+t e, |t| <= R, where |B(x0+te)-B(x0)| <= delta |B(x0)|, w = 2 delta+delta^2 < 1"""
    B5, rad, S6 = loop_field(lo, hi, L); sr = rad.sum(0); B = [transport(q, rad, [S6*sr**(6-j)/math.factorial(6-j) for j in range(4)]) for q in B5]; bb = dot(B5, B5); bad = ~(bb.l[0] > 0); bb.l[:, bad] = 0; bb.h[:, bad] = 0; bb.l[0][bad] = bb.h[0][bad] = 1.0
    b5 = bb.sqrt(); bi = b5.inv(); n5 = [q*bi for q in B5]; r = np.sqrt((rad**2).sum(0))*(1+1e-12); d = wire_distance((lo+hi)/2, (lo+hi)/2, L); bz = b5.l[0]
    T = [np.sqrt(sum(MULT[m]*np.maximum(abs(q.l[m]), abs(q.h[m]))**2 for q in B5 for m, e in enumerate(T5.E) if sum(e) == o))*(1+1e-9) for o in range(1, 6)]; best = [np.full(r.shape, np.inf) for _ in range(8)]
    for R in (.04, .055, .075, .095, .12, .16, .21, .28, .37, .5, .65, .85, 1.1, 1.5, 2., 3., 5., 8., 13., 20., 30.):
        q = R/d; ok = (q < .95) & (R > r*1.02); de = (sum(t*R**(o+1)/math.factorial(o+1) for o, t in enumerate(T))+4*.982*L['k']/d*q**6*(7-6*q)/(1-q)**2)/bz*(1+1e-9); w = 2*de+de*de; ok &= w < .98; rt = np.sqrt(np.where(ok, 1-w, 1)); mb = bz*(1+1e-9)*(1-rt)+1e-13; mn = (de+1)/rt-1+1e-13; x = np.where(ok, r/R, .5)
        for j in range(4):                                       # sum_{m>=6} m!/(m-j)! x^(m-j) / R^j, terms to 60, geometric rest
            m = np.arange(6, 61); c = np.array([math.perm(int(p), j) for p in m], float); v = (c[:, None]*x[None]**(m-j)[:, None]).sum(0)+math.perm(61, j)*x**(61-j)/(1-np.minimum(x*1.1, .99)); use = ok & (x < .9); v = v/R**j*(1+1e-9)
            best[j] = np.where(use, np.minimum(best[j], v*mb), best[j]); best[4+j] = np.where(use, np.minimum(best[4+j], v*mn), best[4+j])
    bad = bad | ~np.isfinite(best[3]) | ~np.isfinite(best[7]); best = [np.where(bad, 0, v) for v in best]; be = transport(b5, rad, best[:4]); bad = bad | ~(be.l[0] > 0); be.l[0][bad] = 1.0
    return B, be, [transport(q, rad, best[4:]) for q in n5], bad
mag = lambda iv_: np.maximum(abs(iv_[0]), abs(iv_[1]))
nrm = lambda v: upw(upw(np.sqrt(upw(upw(v[0]*v[0])+upw(v[1]*v[1]))+upw(v[2]*v[2]))))*(1+1e-15)
def geometry(lo, hi, L):
    """upper bounds over boxes (per mm^m): r1[a] = |d_a n|, r2[a,b] = |(d_ab n)_perp|, r3[a,b,c], s1, s2, s3 = |derivatives of |B||, dB1[a] = |d_a B|, dB2, dB3 (HS), b0, b1, signed d_z|B|"""
    B, be, n, bad = enclose(lo, hi, L); N = lo.shape[1]                      # bad: |B| = 0 not excluded; such cells are refused when they are used
    ax = range(3); r1 = np.zeros((3, N)); r2 = np.zeros((3, 3, N)); r3 = np.zeros((3, 3, 3, N)); s1, s2, s3 = r1.copy(), r2.copy(), r3.copy(); n0 = [(q.l[0], q.h[0]) for q in n]
    def perp(v):
        tl = th = 0.0
        for i in ax: pl, ph = imul(*v[i], *n0[i]); tl, th = dn(tl+pl), upw(th+ph)
        out = []
        for i in ax: pl, ph = imul(tl, th, *n0[i]); out.append((dn(v[i][0]-ph), upw(v[i][1]-pl)))
        return np.minimum(nrm([mag(q) for q in out]), nrm([mag(q) for q in v]))          # both are upper bounds
    # first and second derivatives twice: transported jets, and explicit formulas from the enclosures of B, DB, D^2B and the lower orders; both hold, the intersection is used
    ib = dn(1/be.h[0]), upw(1/be.l[0]); cut = lambda u, v: (np.where(bad, 0, np.maximum(u[0], v[0])), np.where(bad, 0, np.minimum(u[1], v[1]))); add = lambda u, v: (dn(u[0]+v[0]), upw(u[1]+v[1])); sub = lambda u, v: (dn(u[0]-v[1]), upw(u[1]-v[0]))
    B0 = [(q.l[0], q.h[0]) for q in B]; ip = lambda u, v: add(add(imul(*u[0], *v[0]), imul(*u[1], *v[1])), imul(*u[2], *v[2])); DB = [[B[i].d(a) for i in ax] for a in ax]
    db = [cut(imul(*ip(B0, DB[a]), *ib), be.d(a)) for a in ax]; Dn = [[cut(imul(*sub(DB[a][i], imul(*n0[i], *db[a])), *ib), n[i].d(a)) for i in ax] for a in ax]
    for a in ax: r1[a] = nrm([mag(q) for q in Dn[a]]); s1[a] = mag(db[a])
    for a in ax:
        for b in range(a, 3):
            H = [B[i].d(a, b) for i in ax]; dd = cut(imul(*sub(add(ip(DB[a], DB[b]), ip(B0, H)), imul(*db[a], *db[b])), *ib), be.d(a, b))
            v = [cut(imul(*sub(sub(sub(H[i], imul(*n0[i], *dd)), imul(*db[a], *Dn[b][i])), imul(*db[b], *Dn[a][i])), *ib), n[i].d(a, b)) for i in ax]
            r2[a, b] = r2[b, a] = perp(v); s2[a, b] = s2[b, a] = mag(dd)
            for c in ax:
                t = perp([n[i].d(a, b, c) for i in ax])+upw(upw(r1[a]*r1[b])*r1[c]); r3[a, b, c] = r3[b, a, c] = t*(1+1e-15); s3[a, b, c] = s3[b, a, c] = mag(be.d(a, b, c))
    dB1 = np.stack([nrm([mag(B[i].d(a)) for i in ax]) for a in ax]); dB2 = np.sqrt(sum(mag(B[i].d(a, b))**2 for i in ax for a in ax for b in ax)); dB3 = np.sqrt(sum(mag(B[i].d(a, b, c))**2 for i in ax for a in ax for b in ax for c in ax))
    return dict(bad=bad.astype(float), r1=r1, r2=r2, r3=r3, s1=s1, s2=s2, s3=s3, b0=be.l[0], b1=be.h[0], dz=db[2], dx=db[0], dB1=dB1, dB2=dB2*(1+1e-14), dB3=dB3*(1+1e-14))
# ---------------------------------------------------------------- constants of nature (taken as exact), atoms
hb = 1.054571817e-34; h_ = 2*math.pi*hb; qe = 1.602176634e-19; me = 9.1093837e-31; mp_ = 1.67262192e-27; u_ = 1.66053907e-27; eps0 = 8.8541878e-12; kB = 1.380649e-23
mue = 9.2740101e-24*1.00115966; muN = 5.05078374e-27; mr = me*mp_/(me+mp_); a0 = 4*math.pi*eps0*hb**2/(mr*qe**2)
ATOM = {'H': dict(M=me+mp_, A=h_*1.420405752e9, mun=2.79284734*muN, d=qe**2*a0**2/(4*mr)), '107Ag': dict(M=106.905*u_, A=-h_*1.7125e9, mun=-.11368*muN, d=1e-27), '109Ag': dict(M=108.905*u_, A=-h_*1.9769e9, mun=-.13069*muN, d=1e-27)}
def spin(at, b0, b1):
    """per box, SI: gR, gJ (lower bounds of gaps, J), LR, LR2, LJ, LJ2 (1/T, 1/T^2), t1, t2, t3 (derivatives of the mixing angle), smallest and largest |E_j'| of the pairs"""
    A, mp, mn = at['A'], mue+at['mun'], at['mun']; mm = mue-mn; S = abs(A); lo, hi = b0*(1-1e-12), b1*(1+1e-12); q0, q1 = np.sqrt(A*A+4*mp*mp*lo*lo), np.sqrt(A*A+4*mp*mp*hi*hi)
    hs = lambda q, b: A*A/(2*(q+2*mp*b))                          # q/2 - mp*b, decreasing in b
    # E1-E2 = A/2-2mn b-hs, E4-E3 = A/2+2mn b+hs, E1-E3 = A/2+mm b+q/2, E4-E2 = A/2-mm b-q/2
    rng = [(A/2-2*mn*np.where(mn > 0, hi, lo)-hs(q0, lo), A/2-2*mn*np.where(mn > 0, lo, hi)-hs(q1, hi)), (A/2+2*mn*np.where(mn > 0, lo, hi)+hs(q1, hi), A/2+2*mn*np.where(mn > 0, hi, lo)+hs(q0, lo)),
           (A/2+mm*lo+q0/2, A/2+mm*hi+q1/2), (A/2-mm*hi-q1/2, A/2-mm*lo-q0/2)]
    e1 = lambda b, q: 2*mp*mp*b/q                                 # E2' = increasing in b
    d2 = 2*mp*mp*A*A/q0**3
    der = [np.maximum(abs(mm-e1(lo, q0)), abs(mm-e1(hi, q1))), np.maximum(abs(-mm+e1(lo, q0)), abs(-mm+e1(hi, q1))), mm+e1(hi, q1), mm+e1(hi, q1)]
    gR = None; LR = LR2 = 0.0
    for (x, y), dd in zip(rng, der):
        g = np.where(x > 0, x, np.where(y < 0, -y, 0.0))*(1-1e-11)-1e-12*S
        if not (g > 0).all(): raise Refuse('two levels of the spin are not separated in the region')
        gR = g if gR is None else np.minimum(gR, g); LR = np.maximum(LR, dd/g); LR2 = np.maximum(LR2, d2/g)
    bA = S/(2*mp); x0, x1 = lo/bA, hi/bA; t1 = .5/(bA*(1+x0**2)); t2 = np.minimum(x1/(1+x0**2)**2, .3248)/bA**2; t3 = np.minimum(1.0, np.maximum(1, 3*x1**2-1)/(1+x0**2)**3)/bA**3
    return dict(gR=gR, gJ=q0, LR=LR, LR2=LR2, LJ=4*mp*mp*hi/q0**2, LJ2=4*mp*mp*A*A/q0**4, t1=t1, t2=t2, t3=t3, mlo=np.minimum(mm, e1(lo, q0)), mhi=np.maximum(mm, e1(hi, q1)))
def structure(g, sp):
    """the numbers G, Ghat, omega of the paper, (4.1): maximum over the boxes, SI units"""
    c = [1e3, 1e6, 1e9]; r1, r2, r3 = g['r1']*c[0], g['r2']*c[1], g['r3']*c[2]; s1, s2, s3 = g['s1']*c[0], g['s2']*c[1], g['s3']*c[2]; t1, t2, t3, LR, LJ = sp['t1'], sp['t2'], sp['t3'], sp['LR'], sp['LJ']
    H1 = t1+LR; H2 = t1**2+t2+2*t1*LR+sp['LR2']+2*LR**2; K2 = t2+t1*LJ; K3 = t3+2*t2*LJ+t1*(sp['LJ2']+2*LJ**2); w = math.sqrt(2)
    o = lambda x, y: x[:, None]*y[None]; o3 = lambda x, y, z: x[:, None, None]*y[None, :, None]*z[None, None]
    ab_c = lambda x, y: x[:, :, None]*y[None, None]; ac_b = lambda x, y: x[:, None, :]*y[None, :, None]; a_bc = lambda x, y: x[:, None, None]*y[None]
    G1 = r1+t1*s1; G2 = r2+t1*o(r1, s1)+t2*o(s1, s1)+t1*s2
    mix = ab_c(s2, s1)+ac_b(s2, s1)+a_bc(s1, s2)
    G3 = r3+t1*(ab_c(r2, s1)+ac_b(r2, s1))+(t1**2+t2)*o3(r1, s1, s1)+t1*a_bc(r1, s2)+t1*s3+t2*mix+t3*o3(s1, s1, s1)
    iR, iJ = w/sp['gR'], w/sp['gJ']
    h1 = r1*iR+t1*s1*iJ; h2 = (r2+H1*o(r1, s1))*iR+(t1*s2+K2*o(s1, s1))*iJ
    h3 = (r3+H1*(ab_c(r2, s1)+ac_b(r2, s1))+H2*o3(r1, s1, s1)+H1*a_bc(r1, s2))*iR+(t1*s3+K2*mix+K3*o3(s1, s1, s1))*iJ
    e2 = w*(r2+H1*o(r1, s1)+t1*s2+K2*o(s1, s1)); m = lambda x: x.max(-1)*(1+1e-9)
    return dict(G1=m(G1), G2=m(G2), G3=m(G3), h1=m(h1), h2=m(h2), h3=m(h3), E2=m(e2), r1=m(r1), r2=m(r2), s1=m(s1))
def hessian(g, sp, at):
    """upper bound of the norm of Hess(E_j(|B|)+d|B|^2) over the boxes (SI)"""
    s1, s2 = g['s1']*1e3, g['s2']*1e6; b1 = g['b1']; mu = sp['mhi']+2*at['d']*b1; row = s2.sum(0).max(0); fro = np.sqrt((s2**2).sum((0, 1))); mp = mue+at['mun']
    e2 = 2*mp*mp*at['A']**2/np.sqrt(at['A']**2+4*mp*mp*(g['b0']*(1-1e-12))**2)**3+2*at['d']; return float((mu*np.minimum(row, fro)+e2*(s1**2).sum(0)).max()*(1+1e-9))
# ---------------------------------------------------------------- smeared wires: bounds on the whole space
def whole_space(L):
    """currents smeared with the density c(1-(r/rw)^24)^4.  A straight side along t: B = k (t x d) G(d,s), G = int q(|r|) ds, q = Q(r)/r^3 (Q = share of the density within r), q decreasing;
       |d_e B| <= k max(G, -d_d(dG)) for e across the side (d_d(dG) <= G as q' <= 0, and >= int q (1-3d^2/r^2) ds as r^3 q increases), <= k F* along it, F* = max Q/r^2.  Returns b (T), op1 = largest |d_a B| (T/m), hs1, hs2, hs3 (HS norms)"""
    rw, k, a, Lam = L['rw'], L['k'], L['a'], L['Lam']; pp = 24; co = [math.comb(4, m)*(-1)**m/(3+pp*m) for m in range(5)]; Nn = 1/sum(co); n = 1200; t = np.arange(n+1)/n; T0, T1 = t[:-1], t[1:]; e8 = [pp*m for m in range(5)]
    def rng(cf, p, side=0):                                       # largest modulus (side=0), or upper end, of sum cf_m t^p_m on the cells
        l = sum(np.where(c > 0, c*T0**q, c*T1**q) for c, q in zip(cf, p) if c)*Nn; h = sum(np.where(c > 0, c*T1**q, c*T0**q) for c, q in zip(cf, p) if c)*Nn; return np.maximum(abs(l), abs(h))*(1+1e-9)+1e-9
    qd = rng(co, e8); F1 = rng([c*(1+e) for c, e in zip(co, e8)], e8); F2 = rng([c*(1+e)*e for c, e in zip(co, e8)], [max(e-1, 0) for e in e8]); F3 = rng([c*(1+e)*e*(e-1) for c, e in zip(co, e8)], [max(e-2, 0) for e in e8])
    aa = rng([c*e for c, e in zip(co, e8)], [max(e-1, 0) for e in e8]); a1 = rng([c*e*(e-1) for c, e in zip(co, e8)], [max(e-2, 0) for e in e8]); ar = rng([c*e for c, e in zip(co, e8)], [max(e-2, 0) for e in e8]); out = {}
    # second and third derivatives: envelopes integrated along the sides (crude, they matter little)
    grid = np.concatenate([np.arange(0, 6, .02), np.geomspace(6, 60, 60)]); s0, s1 = grid[:-1], grid[1:]
    for nm, e, c, p in (('hs2', np.sqrt(F2**2+6*aa**2), math.sqrt(90), 4), ('hs3', np.sqrt(F3**2+12*a1**2+24*ar**2), math.sqrt(2520), 5)):
        h = max(c, e.max()); out[nm] = 4*k*1e-3/(rw*1e-3)**(p-1)*2*(h+c/(p-1))*(1+1e-6)
    # q as a decreasing function: hull from the right inside, 1/r^3 outside; G(d, y) seen from height y inside the end of the side (half line + piece of length y)
    hull = np.maximum.accumulate(np.concatenate([qd, [1.0]])[::-1])[::-1][:-1]; qf = lambda r: np.where(r < 1, hull[np.minimum((r*n).astype(int), n-1)], 1/np.maximum(r, 1)**3); q0 = float(hull[0]); Fm = 1.0*q0      # Q/r^2 = q r <= q0
    def G(d, y): v = qf(np.sqrt(d*d+s0**2)); return float((v*(s1-s0)).sum()+.5/60**2+(v*np.clip(np.minimum(s1, y)-s0, 0, None)).sum())
    A = a/rw; ds = np.linspace(0, A, 43); ys = np.concatenate([np.linspace(0, 5, 26), [60.0]]); Gs = lambda d: 2*float((qf(np.sqrt(d*d+s0**2))*np.clip(np.minimum(s1, A)-s0, 0, None)).sum()); far = 2*A/(Lam/2/rw)**2*3
    def T(d0, d1, y):                                              # upper bound of max(G, -d_d(dG)) for distances in [d0,d1]
        r = np.sqrt(d0*d0+s0**2); v = qf(r)*np.clip(3*d1*d1/np.maximum(d1*d1+s0**2, 1e-30)-1, 0, None); neg = (v*(s1-s0)).sum()+(v*np.clip(np.minimum(s1, y)-s0, 0, None)).sum()+1.5*d1*d1/60**4; return max(G(d0, y), float(neg))
    def far_(f, d): return max(f(d*1.06**m, d*1.06**(m+1)) for m in (0, 1, 2, 3, 5, 8, 13, 21, 34, 55))
    best = bb = long_ = 0.0; ce = np.concatenate([np.linspace(0, 3, 121), np.geomspace(3, 60, 40)[1:]]); wA = np.clip(np.minimum(s1, A)-s0, 0, None)
    tc = np.array([max(Gs(p), 2*float((qf(np.sqrt(p*p+s0**2))*np.clip(3*q*q/np.maximum(q*q+s0**2, 1e-30)-1, 0, None)*wA).sum())) for p, q in zip(ce[:-1], ce[1:])]); Ts = lambda y: float(tc[ce[1:] > y].max()) if y < 60 else 0.0      # short side: distance >= y, window |s| <= a centred = worst case
    for y0, y1 in zip(ys[:-1], ys[1:]):
        gs, fs = Gs(y0), max(z*1.06*Gs(z) for z in max(y0, .02)*1.06**np.arange(0, 80))
        for d0, d1 in zip(ds[:-1], ds[1:]):
            g2 = max(T(2*A-d1, 2*A-d0, y1), T(2*A-d0, 2*A-d0+1, y1), T(2*A-d0+1, 2*A-d0+3, y1), 2*G(2*A-d0+3, 60.0)); lg = T(d0, d1, y1)+g2; long_ = max(long_, lg); best = max(best, lg+max(gs, Ts(y0))); e2 = max(q*G(p, y1) for p, q in ((2*A-d1, 2*A-d0), (2*A-d0, 2*A-d0+.3), (2*A-d0+.3, 2*A-d0+1), (2*A-d0+1, 2*A-d0+2.5), (2*A-d0+2.5, 2*A-d0+6), (2*A-d0+6, 60.0))); bb = max(bb, d1*G(d0, y1)+e2+fs)
    out['G'] = best; out['op1'] = max(best+far, long_+Fm+far, 2*Gs(0.0)+2*Fm)*k*1e-3/(rw*1e-3)**2*(1+1e-6); out['hs1'] = math.sqrt(3)*out['op1']; out['b'] = (bb+far)*k/rw*(1+1e-6); return out
# ---------------------------------------------------------------- error of the reduction atom -> four components (Section 2 of the paper)
def Mo(j): return math.factorial(j+2)/2.0**(j+1)
S0 = 8/3; NU = [math.sqrt(Mo(2*k)) for k in range(4)]
def poly_mom(p, sh): return sum(c*Mo(j+sh) for j, c in enumerate(p))
HH = [1, 1, .25]; HHP = [-.5, -.75, -.25]; HP2 = [.25, .5, .25]                                  # (1+r/2)^2, h h', h'^2 with h = (1+r/2)e^-r
GR = [3*HH[0], 3*HH[1]+2*HHP[0], 3*HH[2]+2*HHP[1]+HP2[0], 2*HHP[2]+HP2[1], HP2[2]]
NZ = [math.sqrt(poly_mom(HH, 2*k+2)) for k in range(4)]; MZ = [math.sqrt(poly_mom(GR, 2*k)) for k in range(3)]; ZEX = NZ[0]/math.sqrt(3)
def smooth(nf):
    ft = [nf[0]]+[nf[k]+NU[k]*nf[0] for k in (1, 2, 3)]; n = [S0*nf[0]]; m = [n[0]+math.sqrt(2*n[0]*ft[0])]
    for k in (1, 2, 3):
        R = ft[k]+(3*m[0] if k == 1 else k*(k+1)/2*n[k-2]+k*m[k-1]); n.append(S0*R+NU[k]*n[0])
        if k < 3: m.append(n[k]+math.sqrt(2*n[k]*R)+k*n[k-1])
    return n, m
def atom_rate(b, b1, b2, b3, V1, V2):
    """hydrogen; field bounds in T, T/m, T/m^2, T/m^3 (HS), V1, V2 in m/s, (m/s)^2.  returns (error per second, end term)"""
    v0 = hb/(mr*a0); t0 = mr*a0**2/hb; B0 = hb/(qe*a0**2); Mt = ATOM['H']['M']/mr; b, b1, b2, b3 = b/B0, b1*a0/B0, b2*a0**2/B0, b3*a0**3/B0; V1, V2 = V1/v0, V2/v0**2
    Ah = ATOM['H']['A']/(hb**2/(mr*a0**2)); r3 = math.sqrt(3); mu = .51; tot1 = math.sqrt(2)/(2*Mt)+math.sqrt(2)/6+mu; M = lambda k: math.sqrt(Mo(2*k))
    def W(n, m, nV, L=True, first=True): return (b*nV[1] if first else 0)+b*b*(n[2]/8+n[0]/4)+b1*(nV[2]/2+m[2]/3+tot1*n[1])+b*b1*n[3]/6+(b*m[1]/2 if L else 0)
    FG = lambda B1, BB, x1, x0: [B1*(M(k+2)/2*x1+tot1*M(k+1)*x0)+BB*M(k+3)/6*x0 for k in range(4)]
    QD = [M(k+2)/8+M(k)/4 for k in range(4)]; nD, mD = smooth([b*b*x for x in QD]); nDV = smooth([(b*b*V1+2*b*b1/Mt)*x for x in QD])[0]
    fG = FG(b1, b*b1, V1, 1); fGd = FG(b2, b1*b1+b*b2, V1, 1); nG, mG = smooth(fG); nGV = smooth([x+y/Mt for x, y in zip(FG(b1, b*b1, V2, V1), fGd)])[0]
    e = b*V2+b1*V1/Mt; nS, mS, nSV = [b*V1*x for x in NZ], [b*V1*x for x in MZ], [e*x for x in NZ]; n2, m2 = smooth([b*b*V1/2*x for x in NZ]); n2V = smooth([(b*b*V2+2*b*b1*V1/Mt)/2*x for x in NZ])[0]; dV = .52*b1/Mt
    p0 = .765*b2+b1*V1/math.sqrt(2)+1.25*b2*V1+2.13*b2/(2*Mt)+1.25*b*b1
    p1 = ZEX*(b1*V2+r3*b2*V1/(2*Mt)+b*dV)+S0*QD[0]*(2*b*b1*V1+(2*b1*b1+2*r3*b*b2)/(2*Mt))+S0*(FG(b2, b1*b1+b*b2, V2, V1)[0]+FG(r3*b3, r3*(3*b1*b2+b*b3), V1, 1)[0]/(2*Mt)+b1*M(2)/2*dV)+2*(mu*b+Ah)*nG[0]
    p2 = b*e*math.sqrt(60)+W(nS, mS, nSV, False, False)+W(nD, mD, nDV, False)+W(nG, mG, nGV)
    p3 = S0*ZEX/2*(2*b*b1*V2+(2*r3*b*b2+2*b1*b1)*V1/(2*Mt)+b*b*dV)+W(n2, m2, n2V)
    return (p0+p1+p2+p3)/t0*(1+1e-9), (ZEX*b*V1+nD[0]+nG[0]+n2[0])*(1+1e-9)
# ---------------------------------------------------------------- the flight
def wire_distance(lo, hi, L):
    """lower bound of the distance of each box from the thin loop"""
    a, Lam = L['a'], L['Lam']; gap = lambda p, q, c0, c1: np.maximum(0, np.maximum(c0-q, p-c1)); d = np.inf
    for c in ((a, a, 0, Lam), (-a, -a, 0, Lam), (-a, a, 0, 0), (-a, a, Lam, Lam)): d = np.minimum(d, np.sqrt(gap(lo[0], hi[0], c[0], c[1])**2+gap(lo[1], hi[1], c[2], c[3])**2+gap(lo[2], hi[2], 0, 0)**2)*(1-1e-12))
    return d
def ygrid(y0, y1, nodes, sc=1.0):
    y = [y0]
    while y[-1] < y1-1e-9:
        c = y[-1]; st = min(2.0, max(.1, .05*abs(c))) if c < 0 else (.1 if c < 6 else .25); st *= sc; t = min([p for p in nodes+[y1] if p > c+1e-9]); y.append(t if t-c < 1.5*st else c+st)
    return y
class Cache:
    """field data on cells: 'big' = corridor (balls included, y cells widened by .12 mm), 'fine' = paths only (z cells .02 mm, y cells widened by .03 mm)"""
    def __init__(s, L, h, y, zK, xpath=.18, xbig=.30):
        s.L, s.h, s.y, s.zK, s.xpath, s.xbig = L, h, y, zK, xpath, xbig; s.dmin = 1e9
        s.bz = np.linspace(h-zK, h+zK, max(4, math.ceil(2*zK/.08))+1); s.fz = np.linspace(h-zK, h+zK, math.ceil(2*zK/.02)+1); s.big = s.fill(s.bz, np.linspace(0, xbig, 4), 0.0); s.fine = s.fill(s.fz, [0, xpath/2, xpath], 0.0, ('bad', 'b0', 'b1', 'dz', 'dx', 's1'))
    def fill(s, z, x, ext, keys=None):
        ny, nz, nx = len(s.y)-1, len(z)-1, len(x)-1; iy, iz, ix = [q.ravel() for q in np.meshgrid(np.arange(ny), np.arange(nz), np.arange(nx), indexing='ij')]; y, z, x = np.array(s.y), np.array(z), np.array(x)
        lo, hi = np.stack([x[ix], y[iy]-ext, z[iz]]), np.stack([x[ix+1], y[iy+1]+ext, z[iz+1]]); out = {'dist': [wire_distance(lo, hi, s.L)]}
        for a in range(0, lo.shape[1], 1500):
            g = geometry(lo[:, a:a+1500], hi[:, a:a+1500], s.L)
            for k, v in g.items():
                if keys is None or k in keys: out.setdefault(k, []).append(np.stack(v) if isinstance(v, tuple) else v)
            if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 290e6: print('STOPPED: more than 290 MB'); sys.exit(76)
        return {k: (lambda q: q.reshape(q.shape[:-1]+(ny, nz, nx)))(np.concatenate(v, -1)) for k, v in out.items()}
    def get(s, d, z, iy, z0, z1, ey=0.0):
        c0, c1 = np.searchsorted(s.y, s.y[iy]-ey, 'right')-1, np.searchsorted(s.y, s.y[iy+1]+ey, 'left'); a, b = np.searchsorted(z, z0, 'right')-1, np.searchsorted(z, z1, 'left')
        if a < 0 or b > len(z)-1 or c0 < 0 or c1 > len(s.y)-1: raise Refuse('paths leave the corridor |z-h| <= %.2f mm' % s.zK)
        out = {k: v[..., c0:c1, a:b, :].reshape(v.shape[:-3]+(-1,)) for k, v in d.items()}; m = float(out['dist'].min())
        if out['bad'].any(): raise Refuse('|B| may vanish in the region')
        if m <= s.L['rw']: raise Refuse('the region touches the smeared wires')
        s.dmin = min(s.dmin, m)
        return out
def estimates(at, GL, sl, RK, RY, R2, pw, rho, v2, al, H, single=False):
    """Sections 4.1 to 4.4 of the paper along the flight after the clock.  sl: slices (time in s, structure numbers, bound of the Hessian of the level energies); RK, RY, R2: sup |Dn|, |d_y n|, |D^2 n| on K;
       single: only one level is kept in the comparison packet (Section 6), then eps_2^2 is added"""
    M = at['M']; eps = hb/M; mS = mue+abs(at['mun']); MF = mS+2*at['d']*GL['b']; sv = eps/(2*pw); ax = range(3); f = MF*GL['op1']; f2 = mS*GL['hs2']+2*at['d']*(GL['op1']**2+GL['b']*GL['hs2'])
    th1, th2 = 16/(3*rho), 60/rho**2; s1d = lambda t: math.sqrt(pw**2+(sv*t)**2); q0 = np.array([3**.25*sv+al*v2, v2+2*sv, 3**.25*sv+al*v2]); Tt = sum(q[0] for q in sl)
    gam = eps*RK*(RY*v2+RK*(2*al*v2+2*f*Tt/M))+eps**2*(210*RK**2/rho+6*RK*R2); N = Yq = bint = wu = c = cd = smax = dII = t = 0.0; spr = []
    for iy, (dtu, S, hs) in enumerate(sl):
        t += dtu; q = q0+f*t/M; G1, G2, G3, h1, h2, h3 = S['G1'], S['G2'], S['G3'], S['h1'], S['h2'], S['h3']; r1 = S['r1']; om = np.outer(r1, r1); om3 = np.einsum('ac,b->abc', S['r2'], r1)+np.einsum('a,bc->abc', r1, S['r2'])
        V = q+eps*G1; VV = np.outer(q, q)+hb*f2*t/M**2+eps*(np.outer(G1, q)+np.outer(q, G1))+eps**2*(G2.T+3*np.outer(G1, G1)); hbb = np.einsum('abb->a', h3); haab = np.einsum('aab->b', h3); tr2 = np.trace(G2); g2 = float(G1@G1)
        x = eps/2*(2*g2+tr2)+eps*float(h1@S['s1'])*MF+hb*float((h2*VV).sum())+eps*hb*sum(h1[a]*om[b, a]*V[b] for a in ax for b in ax if a != b)+eps/2*hb*float(hbb@V)+eps**2/2*hb*sum(2*h2[a, b]*om[a, b]+h1[a]*om3[b, a, b] for a in ax for b in ax)
        W1 = 2*np.einsum('b,ba->a', G1, G2); C1 = np.einsum('bba->a', G3)+W1
        yp = hb*sum(h1[a]*(eps/2*g2*V[a]+eps**2/2*W1[a]+sum(G1[b]*VV[a, b]+eps*G2[b, a]*V[b] for b in ax)+eps/2*((tr2+g2)*V[a]+eps*C1[a])) for a in ax)
        yp += eps/2*np.trace(S['E2'])+eps/2*hb*float(haab@(V+eps*th1))+eps*th1*G1.sum()+.5*eps*hb*(th1*float((h2*(V[:, None]+V[None])).sum())+th2*(2*h1.sum()*V.sum()+float(h1@V)))+.5*eps**2*hb*(.5*th2*h2.sum()+th1*float((h1[:, None]*om).sum()))
        smax = max(smax, hb*float(h1@V)); spr.append(eps/2*hb*(th1*h1.sum()+np.trace(h2))); N += x*dtu; Yq += yp*dtu
        if iy == 0: Gc = math.sqrt(g2); e2 = float(G1.sum())*pw
        k2 = hs/M; uf = math.sqrt(3)*s1d(t)+t*eps*Gc; den = 1-k2*dtu**2/2
        if den <= .5: raise Refuse('time step too long for the width estimate')
        Um = (uf+c+cd*dtu+gam*dtu**2/2)/den; dd = (k2*Um+gam)*dtu; c, cd = c+cd*dtu+dd*dtu/2, cd+dd; w = math.sqrt(3)*sv+eps*Gc+cd; bint += 4/(3*rho)*w*dtu; wu += w*Um*dtu
        if H: rate, end = atom_rate(GL['b'], GL['hs1'], GL['hs2'], GL['hs3'], math.sqrt(float(q@q)), float(np.sqrt(((np.outer(q, q)+hb*f2*t/M**2)**2).sum()))); dII += rate*dtu
    if H: dII += 2*end
    if not w < f*Tt/M: raise Refuse('the curvature force is not covered')                     # Section 4.3: gamma contains 2 f T/M in place of |X'|-v; one half of it covers w
    b = bint+8*eps*t/rho**2; NN = N+2*smax; A = Yq+spr[0]+max(spr)+8*(pw/rho)**2+16/3*wu/rho**2+b*smax+4/3*Um/rho*NN+(e2**2 if single else 0); B = b+NN; D = ((math.sqrt(2)*B+math.sqrt(2*B*B+4*A))/2)**2
    return dict(D2=2*D, e2=e2, dII=dII, u=Um, w=w, N=N, b=b, A=A, B=B, s=smax, T=t, gam=gam)
def flight(name, C, v1, v2, yc, ys, pw, rho, xs, zs, al, GL, yslit=-20.0):
    """speeds [v1,v2] (m/s); lengths of the geometry in mm, pw, rho in m.  All starting points |x| <= xs, |z-h| <= zs at y = yslit, all directions within al of the y axis"""
    L, h = C.L, C.h; at = ATOM[name]; M = at['M']; eps = hb/M; mS = mue+abs(at['mun']); MF = mS+2*at['d']*GL['b']; sv = eps/(2*pw); r = rho*1e3; ax = range(3); mm = 1e-3; H = name == 'H'
    if r > .085 or xs+.012 > C.xpath: raise Refuse('ball or slit too large for the cells')
    f = MF*GL['op1']; f2 = mS*GL['hs2']+2*at['d']*(GL['op1']**2+GL['b']*GL['hs2']); s1d = lambda t: math.sqrt(pw**2+(sv*t)**2); q0 = np.array([3**.25*sv+al*v2, v2+2*sv, 3**.25*sv+al*v2])
    ic = min(range(len(C.y)), key=lambda n: abs(C.y[n]-yc)); ie = min(range(len(C.y)), key=lambda n: abs(C.y[n]-ys)); assert abs(C.y[ic]-yc)+abs(C.y[ie]-ys) < 1e-9
    # ---- before the clock: y from -infinity to yc, waist of the packets at the clock; s1d = rms width per direction
    e1 = dI = 0.0; mS2 = mS+2*at['d']*GL['b']; V1n = math.sqrt((q0**2).sum()); V2n = float(np.sqrt((np.outer(q0, q0)**2).sum())); tail = 1e-15; Yf = -C.y[0]; assert .034*Yf > max(h, L['a'])+zs+xs+.5
    for n in range(ic):
        s = s1d((yc-C.y[n])*mm/v1); wd = 12*s*1e3; tr = al*max(abs(C.y[n]-yslit), abs(yc-yslit)); dt = (C.y[n+1]-C.y[n])*mm/v1
        if wd > .1 or xs+tr+wd > C.xbig: raise Refuse('packet too wide before the clock')
        g = C.get(C.big, C.bz, n, h-zs-tr-wd, h+zs+tr+wd, wd if n else 0.0); e1 += mS2/hb*float(g['dB1'].max(1).sum())*1e3*s*dt
        if H: rate, end = atom_rate(g['b1'].max()+tail*GL['b'], float(np.sqrt((g['dB1']**2).sum(0)).max())*1e3+tail*GL['hs1'], g['dB2'].max()*1e6+tail*GL['hs2'], g['dB3'].max()*1e9+tail*GL['hs3'], V1n, V2n); dI += rate*dt
    if H: dI += end
    kk, a2, Lm = L['k']*1e-3, 2*L['a']*mm, L['Lam']*mm; far = lambda m, c, Y: c*kk*a2/m*(Y**-m-(Y+Lm)**-m); y = Yf*mm*(1-1e-3)            # |D^m(1/r)| over the rectangle: 6 (one direction), sqrt((2m)!/2^m) (HS)
    while y < 5.0:
        yn = y*1.05; dt = (yn-y)/v1; e1 += mS2/hb*far(3, 7.8, y)*s1d((yn*1.01+yc*mm)/v1)*dt                                  # sum over the three directions a: 3(1+5q+q)+3(1+q+5q^2)+3(q+5q^2) <= 7.8 for |r_x|,|r_z| <= q = .035 r
        if H: dI += atom_rate(far(2, 2, y), far(3, math.sqrt(90), y), far(4, math.sqrt(2520), y), far(5, math.sqrt(113400), y), V1n, V2n)[0]*dt
        y = yn
    A6 = kk*a2*Lm; e1 += mS2/hb*7.8*A6*(pw/(3*v1*y**3)+sv*1.01/(2*v1**2*y**2))
    if H: dI += 2*atom_rate(2*A6/y**3, 10*A6/y**4, 51*A6/y**5, 340*A6/y**6, V1n, V2n)[0]*y/v1                                              # the rate falls at least like 1/y^2
    # ---- the clock runs
    tr = al*max(abs(yc-yslit), abs(yc)); t = 0.0; X = xs+tr; VX = al*v2; Dy = Vy = 0.0; Rw = range(2); z = np.array([[h-zs-tr, h+zs+tr]]*len(Rw)); vz = np.array([[-al*v2, al*v2]]*len(Rw))      # rows: up (levels 1, 2), down (levels 3, 4)
    ext = []
    for iy in range(ic, ie):
        dtu, dtl = (C.y[iy+1]-C.y[iy])*mm/v1, (C.y[iy+1]-C.y[iy])*mm/v2; m = 2e-4
        for _ in range(40):                                                                    # classical paths (mm, m/s); a-priori enclosure, then its verification
            zl = [z[i, 0]+min(0, vz[i, 0])*dtu*1e3-m for i in Rw]; zu = [z[i, 1]+max(0, vz[i, 1])*dtu*1e3+m for i in Rw]; A = np.zeros((len(Rw), 2)); axx = ayy = 0.0
            for i in Rw:
                g = C.get(C.fine, C.fz, iy, zl[i], zu[i], Dy+Vy*dtu*1e3+m); sp = spin(at, g['b0'], g['b1']); dd = 2*at['d']*g['b1']; E0, E1 = sp['mlo']-dd, sp['mhi']+dd
                G0, G1 = -g['dz'][1]*1e3, -g['dz'][0]*1e3; pr = np.stack([E0*G0, E0*G1, E1*G0, E1*G1])/M; A[i] = (pr.min(), pr.max()) if i == 0 else (-pr.max(), -pr.min()); axx = max(axx, float((E1*mag(g['dx'])).max())*1e3/M); ayy = max(ayy, float((E1*g['s1'][1]).max())*1e3/M)
            need = max(abs(A).max(), axx, ayy)*dtu**2/2*1e3*1.0001+1e-9
            if need <= m and X+VX*dtu*1e3+m <= C.xpath: break
            m = need*1.05
        else: raise Refuse('no enclosure of the paths: y %.1f need %.4f X %.4f Dy %.4f' % (C.y[iy], need, X+VX*dtu*1e3, Dy+Vy*dtu*1e3))
        for i in Rw:
            n0 = z[i, 0]+min(vz[i, 0]*dtl, vz[i, 0]*dtu)*1e3+min(A[i, 0]*dtl**2, A[i, 0]*dtu**2)/2*1e3; n1 = z[i, 1]+max(vz[i, 1]*dtl, vz[i, 1]*dtu)*1e3+max(A[i, 1]*dtl**2, A[i, 1]*dtu**2)/2*1e3
            z[i] = n0-1e-9, n1+1e-9; vz[i] = vz[i, 0]+min(A[i, 0]*dtl, A[i, 0]*dtu)-1e-9, vz[i, 1]+max(A[i, 1]*dtl, A[i, 1]*dtu)+1e-9
        X += VX*dtu*1e3+axx*dtu**2/2*1e3+1e-9; VX += axx*dtu+1e-9; Dy += Vy*dtu*1e3+ayy*dtu**2/2*1e3+1e-9; Vy += ayy*dtu+1e-9
        if X+r > C.xbig: raise Refuse('balls leave the cells')
        ext.append((min(zl+[z[:, 0].min()])-r, max(zu+[z[:, 1].max()])+r, Dy+r))
    # ---- the convex set K: |z-h| <= zeta(y), zeta linear between clock and plate, as small as the balls (radius 1.1 rho) allow; |x| <= xbig
    z0K = .13; fr = lambda y: min(1.0, max(0.0, (y-yc)/(ys-yc))); need = [(max(h-e[0], e[1]-h)+.1*r, fr(C.y[n])) for n, e in zip(range(ic, ie), ext)]; z0K = max([z0K]+[p for p, w in need if w < .15]); z1K = max([z0K]+[z0K+(p-z0K)/w for p, w in need if w >= .15]); RK = R2 = 0.0
    for n in range(ic, ie):
        zt = 1.001*(z0K+(z1K-z0K)*fr(C.y[n+1])); g = C.get(C.big, C.bz, n, h-zt, h+zt, 1.1*r+max(q[2] for q in ext)); RK = max(RK, float(np.sqrt((g['r1']**2).sum(0)).max())*1e3); R2 = max(R2, float(np.sqrt((g['r2']**2).sum((0, 1))).max())*1e6)
    sl = []; bmin = 1e9; gmin = 1e99
    for iy in range(ic, ie):
        g = C.get(C.big, C.bz, iy, ext[iy-ic][0], ext[iy-ic][1], ext[iy-ic][2]); sp = spin(at, g['b0'], g['b1']); sl.append(((C.y[iy+1]-C.y[iy])*mm/v1, structure(g, sp), hessian(g, sp, at))); bmin = min(bmin, float(g['b0'].min())); gmin = min(gmin, float(sp['gR'].min()))
    o = estimates(at, GL, sl, RK, RK, R2, pw, rho, v2, al, H); dl = math.sqrt(o['D2'])+e1+o['e2']+dI+o['dII']; loss = dl*dl*(1+1e-6)
    if not loss < 1: raise Refuse('bound above 1 (%.3g)' % loss)
    o.update(loss=loss, e1=e1, dI=dI, up=(z[0, 0]-h, z[0, 1]-h), dn=(z[-1, 0]-h, z[-1, 1]-h), X=X, Dy=Dy, bmin=bmin, gmin=gmin/h_/1e6); return o
up_ = lambda x, n=4: math.ceil(x*10**n+1e-6)/10**n                       # printed numbers are rounded outward
dn_ = lambda x, n=4: math.floor(x*10**n-1e-6)/10**n
def flux(v, T, M):                                                  # share of a thermal beam (weight v^3 exp(-M v^2/2kT)) slower than v
    x = M*v*v/(2*kB*T); return 1-(1+x)*math.exp(-x)
# ---------------------------------------------------------------- the named magnet, beam and plate
def magnet(a=1.4, h=1.6, Lam=45.0, rw=1.2, G=1.406, **kw):
    """rectangular loop 2a x Lam in the plane z = 0, wires smeared within rw, beam axis along y at height h; G = gradient of the two infinite wires at the axis (T/mm)"""
    k = float('%.6g' % (G*(a*a+h*h)**2/(8*a*h))); return dict(a=a, Lam=Lam, rw=rw, k=k, h=h, **kw)
BEAM = dict(xs=.1, zs=.0075, al=1e-4); G0 = .015                     # slit window at y = -20 mm: |x| <= 0.1 mm, |z-h| <= 7.5 um, directions within 1e-4; dark strip |z-h| <= 15 um
def certify(name, T, ys, vmin, vmax, ratio, tries, C, GL, out=print):
    M = ATOM[name]['M']; n = math.ceil(math.log(vmax/vmin)/math.log(ratio)); vs = [vmin*(vmax/vmin)**(i/n) for i in range(n+1)]; tot = good = 0.0; rows = []
    for v1, v2 in zip(vs[:-1], vs[1:]):
        w = flux(v2, T, M)-flux(v1, T, M)-1e-12; tot += w; best = None; msg = ''
        for yc, pw, rho in tries(math.sqrt(v1*v2)):
            try: o = flight(name, C, v1, v2, yc, ys, pw, rho, BEAM['xs'], BEAM['zs'], BEAM['al'], GL)
            except Refuse as e: msg = str(e)[:90]; continue
            if o['up'][0]-rho*1e3 < G0 or o['dn'][1]+rho*1e3 > -G0: msg = 'the two spots reach the dark strip'; continue
            if best is None or o['loss'] < best[0]['loss']: best = (o, yc, pw, rho)
        if best is None: out('%-6s %8.2f..%-8.2f share %.4f  not certified: %s' % (name, v1, v2, w, msg)); continue
        o, yc, pw, rho = best; good += w*(1-o['loss']); rows.append((v1, v2, w, float(o['loss'])))
        out('%-6s %8.2f..%-8.2f share %.4f  loss <= %.4f  (2D %.4f eps1 %.4f atom %.4f) clock %4.0f mm, width %.2f um, ball %2.0f um, paths up %+.3f..%+.3f down %+.3f..%+.3f mm, |B| >= %.2f mT' % (name, v1, v2, w, up_(o['loss']), up_(o['D2']), up_(o['e1']), up_(o['dI']+o['dII']), yc, pw*1e6, rho*1e6, dn_(o['up'][0], 3), up_(o['up'][1], 3), dn_(o['dn'][0], 3), up_(o['dn'][1], 3), dn_(o['bmin']*1e3, 2)))
    out('RESULT %s, beam of %.0f K: certified speeds %.0f..%.0f m/s = share %.4f of the beam; found in the two spots (all speeds) >= %.4f; of the certified speeds >= %.4f; each spot >= %.4f' % (name, T, vmin, vmax, tot, dn_(good*(1-1e-6)), dn_(good/tot*(1-1e-6)), dn_(good/2*(1-1e-6)))); return good, tot, rows
NODES = [-75.0, -55.0, -37.0, -30.0, 0.0, 30.0, 35.0]
if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'H'
    if mode in ATOM or mode == 'Huniform':
        L = magnet(); GL = whole_space(L); C = Cache(L, L['h'], ygrid(-90.0, 36.0, NODES), .62)
        print('MAGNET: loop 2.8 mm x 45 mm, k = mu0 I/4pi = %.6g T mm (I = %.0f A), wires smeared within %.1f mm, beam axis %.1f mm above; whole space |B| <= %.2f T, |d_aB| <= %.0f T/m, |D^2B| <= %.2e T/m^2, |D^3B| <= %.2e T/m^3' % (L['k'], L['k']*1e4, L['rw'], L['h'], up_(GL['b'], 2), up_(GL['op1'], 0), GL['hs2']*1.005, GL['hs3']*1.005))
        if mode == 'Huniform': tries = lambda v: [(-30.0, .6e-6, rho) for rho in ((75e-6,) if v < 4900 else ((55e-6, 45e-6) if v < 6500 else (35e-6, 27e-6, 20e-6)))]; print('the same width .6 um and the same clock -30 mm for all speeds'); certify('H', 663.0, 30.0, 3000.0, 8000.0, 1.04, tries, C, GL)
        elif mode == 'H': tries = lambda v: [(yc, pw, rho) for yc, pw in (((-30.0, .6e-6), (-37.0, .65e-6)) if v < 5000 else ((-30.0, .5e-6),)) for rho in ((75e-6,) if v < 4900 else ((55e-6, 45e-6) if v < 6500 else (35e-6, 27e-6, 20e-6)))]; certify('H', 663.0, 30.0, 3000.0, 8000.0, 1.04, tries, C, GL)
        else: tries = lambda v: [(yc, .18e-6, rho) for yc in ((-55.0, -37.0) if v < 390 else (-75.0,)) for rho in ((70e-6,) if v < 555 else ((55e-6, 40e-6) if v < 720 else ((30e-6, 25e-6) if v < 790 else (20e-6, 15e-6, 12e-6, 9e-6))))]; certify(mode, 1323.0, 35.0, 350.0, 1100.0, 1.04, tries, C, GL)
        print('smallest distance of a used cell from the thin loop: %.3f mm; RSS MB %.0f' % (C.dmin, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
    if mode == 'controls':
        def one(txt, L, v=550.0, yc=-37.0, **kw):
            try:
                GL = whole_space(L); C = Cache(L, L['h'], ygrid(-90.0, 36.0, NODES), .3); o = flight('107Ag', C, v*.99, v*1.01, yc, 35.0, .18e-6, 60e-6, BEAM['xs'], BEAM['zs'], BEAM['al'], GL, **kw); ok = o['up'][0]-.06 >= G0 and o['dn'][1]+.06 <= -G0
                print('CONTROL %-62s -> loss %.4f, up %+.3f, down %+.3f mm: %s' % (txt, o['loss'], o['up'][0], o['dn'][1], 'two spots certified' if ok else 'NOT certified: spots not separated'))
            except Refuse as e: print('CONTROL %-62s -> REFUSED: %s' % (txt, e))
        b0 = 4*magnet()['k']*1.4/(1.4**2+1.6**2)
        one('0: the named magnet (must pass)', magnet()); one('1: uniform counter field, zero of B on the path (must fail)', magnet(extra=-b0)); one('2: counter field, zero 0.05 mm below the axis (must fail)', magnet(extra=-b0*1.0365))
        one('3: beam axis 1.25 mm above the wires (must fail)', magnet(h=1.25)); one('4: a tenth of the current (must fail)', magnet(G=.1406)); one('5: 107Ag at 200 m/s (must fail)', magnet(), v=200.0)
