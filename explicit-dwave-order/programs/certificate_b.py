#!/usr/bin/env python3
"""Program B: second certificate for all numbers of the paper, written separately from program A; no common code.

Here one plaquette with its localised electron is one matrix of dimension 512, built literally from (1.1) with a
Jordan-Wigner transformation and evaluated at V = V_c - 4e-6 in double precision.  Every finite number then gets the pad
PAD = 1e-4 (twice that for g/J), which is larger than its change over V_c - 8.5e-6 <= V <= V_c (Section 10.2) plus rounding.
The chain and the dual multipliers of the linear programmes are evaluated in ball arithmetic.

usage:  certificate_b.py                                  the seven cases of Table 3
        certificate_b.py --case 1/LAM TFAC V1 V2          one case, as in program A
        certificate_b.py --budget                         Table 4: what every term costs
        option --uncoupled                                V=0
exit status 0: proved; 2: refused, with the reason."""
import itertools, sys, time
from math import comb
import numpy as np
from flint import arb, fmpq, ctx
from scipy.optimize import linprog, minimize_scalar
ctx.prec = 100; t0 = time.time(); n = 4; U = 5.; tp = 6.; PAD = 1e-4; EPSV = 8.5e-6

def refused(text): print('REFUSED: '+text); sys.exit(2)
def big(x): return arb(x.upper()) if isinstance(x, arb) else arb(x)
def small(x): return arb(x.lower()) if isinstance(x, arb) else arb(x)
def f_(x): return float(x.mid()) if isinstance(x, arb) else float(x)
def low_(x): return float(x.lower()) if isinstance(x, arb) else float(x)
S = lambda x: (x if isinstance(x, arb) else arb(x)).sqrt()

# ---------------- 1. one plaquette with its localised electron: 8 modes (site + 4 spin) and tau
D8 = 256; a1 = np.array([[0, 1.], [0, 0]]); Z1 = np.diag([1., -1.]); I2 = np.eye(2); I8 = np.eye(D8)
def jw(p, m):
    M = np.eye(1)
    for q in range(m): M = np.kron(M, Z1 if q < p else a1 if q == p else I2)
    return M
c = [jw(p, 8) for p in range(8)]; num = [x.T@x for x in c]; Nop = sum(num); nd = np.round(np.diag(Nop)).astype(int); Par = np.diag((-1.)**nd)
hop = -sum(c[i+4*s].T@c[(i+1) % 4+4*s]+c[(i+1) % 4+4*s].T@c[i+4*s] for i in range(4) for s in (0, 1))
np_ = np.diag([1., 0.]); tx = np.array([[0, 1.], [1, 0]])
def literal(V): return np.kron(hop+U*sum(num[i]@num[i+4] for i in range(4))-(U+V)/2*Nop, I2)+V*np.kron(Nop-4*I8, np_)-tp*np.kron(I8, tx)
Hs = hop+U*sum((num[i]-I8/2)@(num[i+4]-I8/2) for i in range(4)); EN = [np.linalg.eigvalsh(Hs[np.ix_(nd == N, nd == N)])[0] for N in range(9)]
Vc = np.sqrt((tp+EN[2]-EN[4])**2-tp**2); lab = np.repeat(nd, 2)
print('plaquette alone, lowest energies E_N:', ' '.join('%.5f' % x for x in EN), ' E_3-(E_2+E_4)/2=%.4f  V_c=%.10f' % (EN[3]-(EN[2]+EN[4])/2, Vc))
uncoupled = '--uncoupled' in sys.argv; hv = literal(0. if uncoupled else Vc); lev = [np.linalg.eigvalsh(hv[np.ix_(lab == N, lab == N)]) for N in range(9)]; E0 = lev[4][0]
print('lowest levels for N=0..8 minus the one of N=4:', ' '.join('%.6f' % (x[0]-E0) for x in lev), ' next level N=4: %.6f' % (lev[4][1]-E0))
if max(abs(lev[2][0]-E0), abs(lev[6][0]-E0)) > 1e-9: refused('the lowest levels with N=2, 4, 6 are not equal: %.4f 0 %.4f' % (lev[2][0]-E0, lev[6][0]-E0))
PH = I8
for p in range(8): PH = PH@(c[p]+c[p].T)
for p in (1, 3, 5, 7): PH = PH@(I8-2*num[p])
Wp = np.kron(PH, tx); print('particle-hole symmetry: |W h W^-1 - h| = %.1e' % abs(Wp@hv@Wp.T-hv).max())
def orbital_map(perm):
    R = np.zeros((D8, D8)); vac = np.zeros(D8); vac[0] = 1
    for occ in range(D8):
        v = vac.copy(); w = vac.copy()
        for p in reversed([p for p in range(8) if occ >> (7-p) & 1]): v = c[p].T@v; w = c[perm[p % 4]+4*(p//4)].T@w
        R += np.outer(w, v)
    return R
V0 = Vc-4e-6; k = literal(V0); E4 = np.linalg.eigvalsh(k[np.ix_(lab == 4, lab == 4)])[0]; k = k-E4*np.eye(512); ev = np.zeros(512); Q = np.zeros((512, 512)); o = 0
for N in range(9):
    ix = np.where(lab == N)[0]; e_, q_ = np.linalg.eigh(k[np.ix_(ix, ix)]); ev[o:o+len(ix)] = e_; Q[np.ix_(ix, range(o, o+len(ix)))] = q_; o += len(ix)
residual = np.linalg.norm(k@Q-Q*ev)+np.linalg.norm(Q.T@Q-np.eye(512)); off = np.cumsum([0]+[int((lab == N).sum()) for N in range(9)]); assert residual < 1e-10
f = [Q[:, off[N]].copy() for N in (2, 4, 6)]; DU = np.kron(sum((-1)**i*(c[(i+1) % 4+4]@c[i]+c[i+4]@c[(i+1) % 4]) for i in range(4)), I2)
for h in (1, 2):
    if f[h]@DU.T@f[h-1] < 0: f[h] *= -1
P = np.array(f).T; cDs = [f[h]@DU.T@f[h-1] for h in (1, 2)]; Phi = DU+DU.T; signs = [[round(float(v@np.kron(orbital_map(q), I2)@v), 6) for v in f] for q in ([1, 2, 3, 0], [2, 1, 0, 3], [0, 3, 2, 1])]
print('residual %.1e  signs of the three levels: quarter turn %s, reflections %s %s' % (residual, *signs)); assert signs == [[1., -1., 1.]]*3
Dfac = Vc/np.sqrt(tp**2+Vc**2); odd = np.concatenate([ev[off[N]:off[N+1]] for N in (1, 3, 5, 7)]); evn = np.sort(np.concatenate([ev[off[N]:off[N+1]] for N in (0, 2, 4, 6, 8)])); Gam, Gae = odd.min()-1e-5, evn[3]-1e-5
ph = np.linalg.norm(Phi, 2); PG = np.linalg.norm(Phi@P-P@(P.T@Phi@P), 2)
print('Gamma=%.6f Gamma_e=%.6f c_D=%.5f %.5f |Phi|=%.6f |G Phi P|=%.4f' % (odd.min(), evn[3], *cDs, ph, PG)); assert abs(P.T@Phi@P-cDs[0]*np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]])).max() < 1e-9

# ---------------- 2. letters, the function rho, second order
wa = np.array([1, 0, -1, 0])/np.sqrt(2); we = np.array([0, 1, 0, -1])/np.sqrt(2); md = [sum(w[i]*c[i+4*s] for i in range(4)) for w in (wa, we) for s in (0, 1)]
let = [np.kron(m.T, I2) for m in md]+[np.kron(m, I2) for m in md]; par = np.kron(Par, I2); Rt = [Q.T@(x@P) for x in let]; Lt = [(Q.T@(x.T@P)).T for x in let]     # 0..3 creators, 4..7 annihilators
E = ev.copy(); words = []
for i in range(8):
    for j in range(8):
        if (i < 4) != (j < 4): continue
        T = np.einsum('am,mc->acm', Lt[i], Rt[j])
        if abs(T@np.exp(-np.outer(E, np.linspace(0, 6, 40)))).max() > 1e-9: words.append((i, j, T))
w1 = words[0][2][1, 0]; rho = lambda s, w=None: np.exp(-np.outer(np.atleast_1d(s), E))@(w1 if w is None else w); w1 = w1*np.sign(rho(0.)[0]); s_ = np.linspace(0, 6, 40); bad = 0
for i, j, T in words:
    y = [rho(s_, T[ab]) for ab in (((1, 0), (2, 1)) if i < 4 else ((0, 1), (1, 2)))]; bad = max(bad, abs(y[0]-y[1]).max(), abs(abs(y[0])-abs(rho(s_))).max())
assert len(words) == 8 and bad < 1e-10; sel = abs(w1) > 1e-14; wr, Er = w1[sel], E[sel]
H9 = np.zeros((3, 3, 3, 3)); K2 = 1/(np.where(E < 1e-3, 1., E)[:, None]+np.where(E < 1e-3, 1., E))
for i in range(8):
    for j in range(8):
        T = np.einsum('am,mc->acm', Lt[i], Rt[j])
        if abs(T).max() > 1e-12: T = T.reshape(9, 512); H9 += (T@K2@T.T).reshape(3, 3, 3, 3).transpose(0, 2, 1, 3)
H9 = H9.reshape(9, 9); s1 = np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]])/np.sqrt(2); ld = np.array([[0, 0, 0], [1, 0, 0], [0, 1, 0]])*1.; is2 = (ld-ld.T)/np.sqrt(2); XY = np.kron(s1, s1)+np.kron(is2, is2); s3 = np.diag([-1., 0, 1]); s3q = s3@s3; I3 = np.eye(3)
bas = [XY, np.kron(s3, s3), np.eye(9), np.kron(s3q, I3)+np.kron(I3, s3q), np.kron(s3q, s3q)]; co = np.linalg.lstsq(np.array([b.ravel() for b in bas]).T, H9.ravel(), rcond=None)[0]
assert abs(sum(x*b for x, b in zip(co, bas))-H9).max() < 1e-10 and abs(co[0]-4*(np.outer(wr, wr)/(Er[:, None]+Er)).sum()) < 1e-10
print('eight words, one function (deviation %.0e); J=%.7f Delta=%.6f c0/J=%.6f e/J=%.6f g/J=%.6f' % (bad, co[0], *(co[1:]/co[0])))
# ---------------- 3. norms on the three levels
BB = [jw(p, 4) for p in range(4)]; BB = BB+[-x.T for x in BB]; BB = np.array([[x.T@y for y in BB] for x in BB])       # T_u = -tau sum_i (i Pi) bath_i
def Tnorm(vlist):
    M = np.zeros((48, 48))
    for v in vlist: Y = np.array([x@(par@v) for x in let]); M += np.einsum('lkab,lkuv->aubv', np.einsum('lma,kmb->lkab', Y, Y), BB).reshape(48, 48)
    return np.sqrt(np.linalg.eigvalsh(M)[-1])
cP = Tnorm([P]); X = [Q@R for R in Rt]; XP = [x@(par@P) for x in let]; YP = [X[4+i] for i in range(4)]+[-X[i] for i in range(4)]
tP = np.sqrt(np.linalg.eigvalsh(np.einsum('lkab,lkcd->acbd', np.einsum('lma,kmb->lkab', XP, XP), np.einsum('lma,kmb->lkab', YP, YP)).reshape(9, 9))[-1])
bs = np.linalg.svd(np.concatenate(X, axis=1), full_matrices=False); Bq = bs[0][:, bs[1] > 1e-9]
def transfer(sign): return np.linalg.norm(sum(np.kron(P.T@x@par@Bq, Bq.T@y@P) for x, y in zip(let, [let[4+i] for i in range(4)]+[-sign*let[i] for i in range(4)])), 2)
tM, tC = transfer(1), transfer(-1)
# ---------------- 4. integrals over s
l = 1.25/float(odd.min()); lE = lambda x: (1-np.exp(-l*x))/x; assert rho(np.linspace(0, l, 401)).min() > l/400*(abs(wr)@Er)
r0 = (wr*lE(Er)).sum(); khat = 4*(np.outer(wr, wr)*lE(Er[:, None]+Er)).sum(); Nc = 1000; hh_ = l/Nc; sg_ = np.arange(Nc+1)*hh_; Rh = rho(sg_)
al = np.array([np.sqrt(np.linalg.eigvalsh(sum(R.T@(np.exp(-2*s*E)[:, None]*R) for R in Rt))[-1]) for s in sg_]); kal = np.array([np.sqrt(np.linalg.eigvalsh(sum(R.T@((E**2*np.exp(-2*s*E))[:, None]*R) for R in Rt))[-1]) for s in sg_])
Bs = np.array([Tnorm([Q@(np.exp(-s*E)[:, None]*R) for R in Rt]) for s in sg_])
rU = np.maximum(Rh[1:], Rh[:-1])+abs(np.diff(Rh)); aU = al[:-1]; BU = np.maximum(Bs[1:], Bs[:-1])+2*kal[:-1]*hh_; IA = np.cumsum(aU)*hh_; Ib = np.cumsum(BU)*hh_; up = 1+3*PAD
Ira = (rU*aU).sum()*hh_*up; Iral = (rU*aU*(l-sg_[:-1])/2).sum()*hh_*up; Irb = (rU*Ib).sum()*hh_*up; IrA = (rU*IA).sum()*hh_*up
print('c_P=%.5f t_P=%.5f t_M=%.5f t_C=%.5f l=%.4f int rho=%.6f khat=%.6f B(0)=%.4f alpha(0)=%.4f' % (cP, tP, tM, tC, l, r0, khat, Bs[0], al[0]))
print('int rho alpha=%.4f, int rho beta=%.4f, int rho int alpha=%.4f  t=%.0f s' % (Ira, Irb, IrA, time.time()-t0), flush=True)
pad = lambda x, p=PAD: arb(float(x), p); r0U = arb(r0*up); kL = arb(khat*(1-3*PAD)); Jb = pad(co[0]); DJ = pad(co[1]); c0J = pad(co[2]); eJ = pad(co[3]); gJ = pad(co[4], 2*PAD)
cPu, tPu, tMu, tCu = [arb(x*(1+PAD)) for x in (cP, tP, tM, tC)]; cDl = arb(min(cDs)*(1-PAD)); PhU = arb(ph*(1+PAD)); PGu = arb(PG*(1+PAD)); Go0 = arb(Gam); Ge0 = arb(Gae)
# ---------------- 5. averages over the wave vector: closed walks on Z^3, Watson's integral from Gamma functions
g_ = lambda p, q: arb(fmpq(p, q)).gamma(); W3 = S(6)/(32*arb.pi()**3)*g_(1, 24)*g_(5, 24)*g_(7, 24)*g_(11, 24); NM = 900
mom = [arb(fmpq(sum(comb(m, j)**2*comb(2*j, j) for j in range(m+1))*comb(2*m, m), 36**m)) for m in range(NM+3)]; Mo = lambda k: mom[k//2] if k % 2 == 0 else arb(0); v_ = [fmpq(3, 16), fmpq(1, 2), fmpq(3, 8), fmpq(0), fmpq(-1, 16)]
def Ehalf(sh):
    r = arb(0); ck = arb(1)
    for q in range(2*NM-6): r += ck*sum((arb(vv)*Mo(q+m+sh) for m, vv in enumerate(v_)), arb(0)); ck = ck*(2*q+1)/(2*q+2)
    return big(r+2*ck*(W3-sum(mom[:NM-3], arb(0))))
I0, I1 = Ehalf(0), Ehalf(1); IW = W3-(13-arb(1)/6)/16; print('Watson %s  E[v/sqrt(1-g)]<=%.6f E[g v/sqrt(1-g)]<=%.6f E[v/(1-g)]=%.7f' % (W3.str(12), f_(I0), f_(I1), f_(IW)))
# ---------------- 6. m(d',xi) on the 256 states of a block
st = list(itertools.product((-1, 0, 1, None), repeat=4)); ix = {s: i for i, s in enumerate(st)}; C2 = np.zeros((256, 256)); Qd = np.zeros(256); Md = np.zeros(256)
for s, i in ix.items():
    v = [x for x in s if x is not None]; Qd[i] = sum(abs(x) for x in v); Md[i] = sum(v); C2[i, i] = 2*len(v)+sum(v)**2-sum(x*x for x in v)
    for p in range(4):
        for q in range(4):
            if p != q and s[p] is not None and s[q] is not None and s[p] < 1 and s[q] > -1: t = list(s); t[p] += 1; t[q] -= 1; C2[ix[tuple(t)], i] += 2.
ew, ov = np.linalg.eigh(C2); Sj = (np.sqrt(1+4*np.maximum(ew, 0))-1)/2; assert abs(Sj-np.round(Sj)).max() < 1e-7 and np.round(Sj).max() == 4; wm = ov@np.diag(4-np.round(Sj))@ov.T
tab = {(d, x): float(np.linalg.eigvalsh(np.diag(-d*Qd+x*Md**2)-12*wm)[-1])+1e-8 for d in [*range(15), 16, 18, 20, 24] for x in (-1, -.5, 0, .25, .5, .75, 1, 1.5, 2, 3, 4, 6)}
F_ = lambda a, b=1: arb(fmpq(a, b)); nn = n*n
CON = [((1, 1, 0, 0), F_(6*nn+n, 6)), ((1, -1, 0, 0), F_(nn)), ((1, 0, 1, 0), F_(n*(n+1))), ((0, 1, -1, 0), F_(0)), ((0, -1, -1, 0), F_(0)), ((0, 0, 1, -n), F_(0)), ((0, 0, 0, 1), F_(n))]+[((3, 3, x, -d), F_(6*nn+n, 2)+arb(m)) for (d, x), m in tab.items()]
def lpU(ob, con):
    A = np.array([[f_(x) for x in cc] for cc, _ in con]); r = linprog([-f_(x) for x in ob], A, [f_(y) for _, y in con], bounds=[(-20, 20)]*2+[(0, 20)]*2, method='highs'); assert r.status == 0, r.message
    mu = [arb(max(0., -x)) for x in r.ineqlin.marginals]; val = sum((m*y for m, (_, y) in zip(mu, con) if m > 0), arb(0))
    for q in range(4): z = arb(ob[q])-sum((m*arb(cc[q]) for m, (cc, _) in zip(mu, con) if m > 0), arb(0)); val += 20*(big(abs(z)) if q < 2 else arb(max(0., float(z.upper()))))
    return big(val)
Hn = H9/co[0]; Zp = np.kron(s1, I3)+np.kron(I3, s1); Zp = Zp@Zp; Zm = np.kron(s1, I3)-np.kron(I3, s1); Zm = Zm@Zm; mz = np.array([a-b for a in (-1, 0, 1) for b in (-1, 0, 1)]); keep = mz[:, None] == mz
def Xb(lo_, hi_):
    out = []
    for A in (Zp@Hn@Zp, Zm@Hn@Zm, Zp@Hn@Zm+Zm@Hn@Zp):
        A = A*keep; top = lambda m: max(0., np.linalg.eigvalsh(A-m*XY)[-1]); g = lambda m: top(m)+max(m*lo_, m*hi_); ms = np.linspace(-60, 60, 241); m = ms[int(np.argmin([g(m) for m in ms]))]
        out.append(arb(g(minimize_scalar(g, bounds=(m-.6, m+.6), method='bounded').x)+6e-3))
    return out
# ---------------- 7. the chain at one coupling
def chain(lam, vlo, vhi, r=0., off=()):          # T <= r lam^2; off: names of errors switched off, only for the budget
    lam = arb(lam); z = 6*n; tau = lam*S(z); Jp = Jb*lam*lam; T = arb(r)*lam*lam; hot = r > 0; on = lambda key, x: arb(0) if key in off else x; go, ge = small(Go0-231*T), small(Ge0-231*T); kp = F_(1, 1000) if hot else arb(0)
    df = arb(Dfac, 2e-6); dl = small((df*arb(vlo)-6*n*eJ)/Jb); dh = big((df*arb(vhi)-6*n*eJ)/Jb); De = big(df*arb(vhi)*lam*lam); ent = on('entropy', big(T/Jp*n*(3+arb(1e-300)).log()) if hot else arb(0)); gp = arb(max(0., float((gJ/Jb).upper())))
    if hot: assert 512*(-kp*ge/T).exp() < arb(1e-300)
    s2 = arb(round((1-f_(dh)*n/(4*3*nn))/2, 4)); e1 = small(3*nn*(4*s2*(1-s2)+c0J/Jb+gJ/Jb*s2*s2)-dh*n*s2); per = big(1+c0J/Jb+2*eJ/Jb+gp); etot = 3*nn*per; eta = on('trial', 2*z*z*per*Jp/(2*Go0)); Dl = DJ/Jb; ob1 = (arb(3), 3*Dl, arb(0), 3*gp*n-dl); e2 = []
    for th in (.4, .5, .55, .6, .65, .7, .75, .8, .85): th = arb(th); e2.append((th, lpU([arb(3)/th, 3*Dl/th, arb(0), (3*gp*n+(1-th)*6*n*eJ/Jb)/th-dl], CON)+3*nn*c0J/Jb/th))
    def er(p):
        q = S(p); g = big(4*tau*q/ge); q0 = big(4*tau*q/go); q2 = big((tPu*lam+4*S(2)*lam*g+8*tau*q)/(2*go)); qG = big((4*lam*q+4*tau*(g+q2))/(go+ge)); qG0 = big(4*tau*(g+q0)/(go+ge)); q3 = big((2*tPu*lam*q+8*S(2)*lam*qG+4*tau*(2*q2+q0))/(3*go)); d1 = big(z*(lam*tMu*q+4*lam*qG+4*tau*q2)/go)
        assert min(map(low_, (q, g, q0, q2, qG, qG0, q3, d1))) > 1e-9; E1 = 3*nn*4*(z-1)*tPu*lam*q3*q; E2 = 3*nn*2*(tMu*lam*q*(d1+S((z-1)*(q0*q0+qG0*qG0)))+8*lam*q*qG); E3 = 3*nn*8*S(2)*lam*q2*g
        return [on('E%d' % (i+1), big(x/Jp)) for i, x in enumerate((E1, E2, E3))], big(q), g, q0
    p = big((4*tau/go)**2)
    for it in range(80):
        E = er(p)[0]; tot = sum(E, arb(0)); K = min((big((v-e1+eta*etot+tot+ent)/(1-t-kp)) for t, v in e2), key=f_); pn = big(K*Jp/(n*go))
        if f_(pn) >= f_(p)*(1-1e-9): break
        p = pn
    E, q, g, q0 = er(p); tot = sum(E, arb(0)); rhs = e1-eta*etot-tot-ent-on('entropy', kp*K)-3*nn*c0J/Jb; con = CON+[(tuple(-x for x in ob1), big(-rhs))]
    Pl = -lpU((arb(-1), arb(0), arb(0), arb(0)), con); Ql = max(0., -float(lpU((arb(0), arb(0), arb(0), arb(-1)), con).upper())); rb = small(Pl/2)
    xp, xm, xx = Xb(max(0., float(Pl.lower())/nn), (nn+n/12)/nn); X0 = F_(3, 2)*nn*(xp+xm+xx); X1 = F_(3, 2)*nn*(xp-xm-xx); h = arb(float(max(f_(X0/K), 1e-9)**.5)); C0 = big(h*K+X0/h+4*tot+2*(dh+6*n*eJ/Jb)*arb(max(0., n-1.5*Ql))); C1 = big(X1/h); rr = C1/C0; assert 0 < low_(rr) and f_(rr) < 1
    g0 = F_(6, 10); sq = S(1+rr*g0); Av = sq*I0+rr/(2*sq)*(I1-g0*I0); j = lam*lam*kL; Tp = T/(1-2*arb(l)*T); A = S(Jb*C0/(6*kL))/2*Av+Tp/(6*j)*IW; sa = 2*arb(l*up)*lam*lam*(8*n*r0U)**2; ea = sa*(F_(9, 8)*(3*Tp+2*S(Tp*Tp+6*j*Jp*C0))/(8*j*kL)+Tp/(2*j*kL)); cc = 2 if hot else 1
    sO = arb(n)*F_(10001, 10000) if hot else S(F_(n*(n+1), 2)); pg = g*g; cT = S(n)*cPu*tau*S(1+n*p)+n*cPu*tau*q+De*n; n32 = n*S(n)
    pt = [2*S(n)*sO*r0U*S(4*n*(p+pg)+n*(n-1)*(tCu*p+16*q*g+4*pg)), 2*n32*sO*(tau*(arb(Irb)+cPu*q*arb(IrA))+De*arb(IrA)), (2*n32 if hot else 2*n*S(1+n*p))*cT*arb(Iral), 2*nn*(n-1)*(q0+p)*arb(Ira), 2*nn*g*arb(Ira)]
    pt = [big(x/(S(2)*kL)) for x in pt]; se = sum(pt, arb(0)); F = small(rb-A-cc*F_(9, 8)*se-ea); m1 = small(S(2)*kL*F/(cc*4*n*r0U*F_(10001, 10000))); a = small(S(2)*cDl*m1-n*(PhU*(q0+g)+PGu*g)); other = big((2*n*(q0+2*g))**2)
    return dict(F=F, a=a, other=other, rho_b=rb, A=A, parts=[cc*F_(9, 8)*x for x in pt], ea=ea, C0=C0, d=f_(dl), loss=S(2)*cDl*m1-a)
def run(inv, r, v1, v2, want, cells=90):
    if v2/inv**2 >= EPSV: refused('V_c-V up to %.2e lies outside the range %.1e covered by the pads' % (v2/inv**2, EPSV))
    gr = np.linspace(v1, v2, cells+1); R = [chain(fmpq(1, inv), gr[i], gr[i+1], r) for i in range(cells)]; k = min(range(cells), key=lambda i: low_(R[i]['F'])); F, a = low_(R[k]['F']), min(low_(x['a']) for x in R)
    print('lambda=1/%d T<=%g lambda^2 v in [%g,%g] (%d cells): min F=%.4f at v=%.1f, min a=%.4f, other pairs<=%.2e  t=%.0f s' % (inv, r, v1, v2, cells, F, gr[k], a, max(float(x['other'].upper()) for x in R), time.time()-t0), flush=True)
    if not F > 0: refused('F=%.4f is not positive: no order is proved for this input' % F)
    if not a > want: refused('a=%.4f is not above %g' % (a, want))
if '--budget' in sys.argv:
    for inv, r in ((1500, 0.), (2000, .25)):
        g = lambda *off: f_(chain(fmpq(1, inv), 9., 9.1, r, off)['rho_b']); w = chain(fmpq(1, inv), 9., 9.1, r); names = ('entropy', 'trial', 'E1', 'E2', 'E3'); full = f_(w['rho_b'])
        print('budget 1/%d T<=%g lambda^2, v=9: rho_b without errors %.3f; alone switched off: ' % (inv, r, g(*names))+', '.join('%s %.3f' % (x, g(x)-full) for x in names)+'; rho_b %.3f; A %.3f; overlap (a)-(e) %s; e_a %.4f; F %.3f; a %.4f, of which lost from S^1 to Phi %.4f' % (full, f_(w['A']), ' '.join('%.3f' % f_(x) for x in w['parts']), f_(w['ea']), low_(w['F']), low_(w['a']), f_(w['loss'])))
    print('RESULT program B: budget printed')
elif '--case' in sys.argv:
    i = sys.argv.index('--case'); run(int(sys.argv[i+1]), *map(float, sys.argv[i+2:i+5]), 0.); print('RESULT program B: this case is proved')
else:
    for inv, r, want in ((1500, 0., .30), (2000, 0., .49), (4000, 0., .66), (2000, .25, .06), (2500, .25, .13), (4000, .25, .21), (3000, .5, .08)): run(inv, r, 9., 18., want)
    print('RESULT program B: all 7 cases proved')
