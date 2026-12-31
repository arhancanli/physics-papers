"""Spectrum of the linearisation at the pulse (ball arithmetic, python-flint). usage: evans.py MATRICES MODE ...
build TRANSFER          : products of the transfer matrices of pulse.py, about .02 ms each, as polynomials in lam; writes MATRICES
contour DELTA OUT [damage] : essential spectrum (Routh-Hurwitz), energy bound for the eigenvalues with Re lam >= -DELTA, then balls for the Evans function on boxes that cover the contour; writes OUT
sign                    : signs of the Evans function at real points on both sides of 0
floating OUT            : values of the normalised Evans function on the contour in double precision, for the figure only
The error of a transfer matrix for complex lam is complex. It is kept apart from the real coefficients: T(lam) = sum_j lam^j P_j + E(lam),
P_j a matrix of doubles, taken as exact, and |E(lam)_ab| <= err_ab for all complex lam with |lam| <= Lam
(five values of Lam; each box of the contour takes the smallest one that is allowed). In the balls E(lam) is a complex square."""
import sys, os, time, resource; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from hhcert import *
fil, mode = sys.argv[1], sys.argv[2]; dl = q(sys.argv[3]) if mode == 'contour' else q('2/5'); t0 = time.time(); d = np.load(sys.argv[3] if mode == 'build' else fil)
def pr(*a): print(*a, round(time.time()-t0, 1), 's', flush=True)
ctx.dps = 90; KB = arb(str(d['Kstr']))+ball(arb(10)**(-100)); s = HH(KB, str(d['temp'])); o = rest_data(s); R, M, r0, nS, kap, H = [o[k] for k in ('R', 'M', 'r0', 'nS', 'kap', 'H')]; mu0 = o['lam'][0]
f, g0, G0, F0, gam0 = field([acb(x) for x in R], s.K, s.phi, s); g0 = g0.real; G0 = [x.real for x in G0]; F0 = [x.real for x in F0]; gam0 = [x.real for x in gam0]; df = float(dl)
# ---- essential spectrum: roots s of (s+g0+t)prod(s+gam)+sum G F prod' = 0 with t = kappa^2/K >= 0; shift s = sig-dl; Routh-Hurwitz with coefficients linear in t
def pmul(a, b): c = [arb(0)]*(len(a)+len(b)-1); [c.__setitem__(i+j, c[i+j]+x*y) for i, x in enumerate(a) for j, y in enumerate(b)]; return c
def padd(a, b, sg=1): n = max(len(a), len(b)); a = a+[arb(0)]*(n-len(a)); b = b+[arb(0)]*(n-len(b)); return [x+sg*y for x, y in zip(a, b)]
gs = [x-dl for x in gam0]; e1, e2, e3 = sum(gs, arb(0)), gs[0]*gs[1]+gs[0]*gs[2]+gs[1]*gs[2], gs[0]*gs[1]*gs[2]; g1 = [g0-dl, arb(1)]; GF = [x*y for x, y in zip(G0, F0)]
c3 = padd(g1, [e1]); c2 = padd(pmul(g1, [e1]), [e2+sum(GF, arb(0))]); c1 = padd(pmul(g1, [e2]), [e3+sum(GF[i]*(e1-gs[i]) for i in range(3))]); c0 = padd(pmul(g1, [e3]), [GF[0]*gs[1]*gs[2]+GF[1]*gs[0]*gs[2]+GF[2]*gs[0]*gs[1]])
h2 = padd(pmul(c3, c2), c1, -1); h3 = padd(pmul(h2, c1), pmul(pmul(c3, c3), c0), -1); okH = all(bool(x > 0) for p in (c3, c2, c1, c0, h2, h3) for x in p if not bool(x == 0))
pr('Hurwitz essential spectrum Re < -%s:' % dl.str(4, radius=False), okH, 'smallest coefficients', [min(float(x) for x in p) for p in (c3, c2, c1, c0, h2, h3)]); assert okH
# ---- cells and tails: distances to rest
dist = d['dist'].astype(float); z = d['z']; h = d['h']; aSi = rowmax(o['Si']); y1 = float(d['y1']); m = len(z); assert float(aSi)*dist[0] < 1e-13 and float(d['a1']) < .01 and y1 < .01
dL = float(nS*aSi)*dist[0]*1.01; dR = float(nS)*2**.5*y1*1.0001; Mf = np.array([[float(M[i, j]/r0) for j in range(5)] for i in range(5)])*1.0000001; Kf = float(KB)
c = d['cells'].astype(float); hiG = c[:, 2:5].T; hiF = c[:, 5:8].T; lg = c[:, 8]; lc = c[:, 9:12].T-df*1.0000001
def tl(D): return ([abs(float(G0[i]))*1.0000001+Mf[1, 2+i]*16*64/Kf*D for i in range(3)], [abs(float(F0[i]))*1.0000001+Mf[2+i, 0]/64*D for i in range(3)], [float(gam0[i])*(1-1e-7)-Mf[2+i, 2+i]*D-df*1.0000001 for i in range(3)])
def schur(lc, tL, tR):                              # positive float64 arithmetic; the result is multiplied by 1.0001
    e = np.exp(-lc*h); one = (1-e)/lc
    def T(p, pL, pR, A, B, tL, tR, rev=False):      # sup over cells of sum_i A_i(z) int exp(-int lc) B_i p
        r = range(m-1, -1, -1) if rev else range(m); out = np.zeros(m); I = np.array([tL[1][i]*pL/tL[2][i] for i in range(3)]); oL = float(np.dot(tL[0], I))
        for k in r: b = B[:, k]*p[k]; out[k] = np.dot(A[:, k], I+b*h[k]); I = I*e[:, k]+b*one[:, k]
        return out, oL, float(np.dot(tR[0], I+np.array(tR[1])*pR/np.array(tR[2])))
    sw = lambda t: (t[1], t[0], t[2]); p, pL, pR = np.ones(m), 1., 1.; ep = .004
    for _ in range(14):
        Q, QL, QR = T(p, pL, pR, hiG, hiF, tL, tR); nq = Q.max()*ep; qv, qL, qR = Q+nq, QL+nq, QR+nq
        P, PR, PL = T(qv, qR, qL, hiF, hiG, sw(tR), sw(tL), True); B = max((P/p).max(), PL/pL, PR/pR); np_ = P.max()*ep
        A = max((Q/qv).max(), QL/qL, QR/qR); best = (A*B)**.5; p, pL, pR = P+np_, PL+np_, PR+np_; sc = p.max(); p, pL, pR = p/sc, pL/sc, pR/sc
    return best*1.0001
assert lc.min() > 0; tL, tR = tl(dL), tl(dR); C0 = schur(lc, tL, tR); gm = min(lg.min(), float(g0)*(1-1e-7)-Mf[1, 0]*16/Kf*max(dL, dR)); assert gm > .29
R1 = C0-gm; R2 = C0+(Kf*1.0000001*max(C0+df-gm, 0))**.5; pr('coupling norm C0 = %.3f  inf g = %.4f  inf gam-delta' % (C0, gm), lc.min(1), ' => eigenvalues with Re >= -%s: Re <= %.2f, |Im| <= %.2f' % (dl.str(4, radius=False), R1, R2)); R1, R2 = np.ceil(R1)+1, np.ceil(R2)+1; Lam = float(np.hypot(R1, R2))*1.0000001+1
if mode == 'build':                                 # ---- group polynomials, real coefficients and complex error apart
    ctx.dps = 30; mid, rad = d['mid'], d['rad']; J = 24; Lb = arb(Lam); ke = min(int(np.searchsorted(z, 20.)), m); k = 0; G_ = []; jm = 0
    BD = [Lam*x for x in (.1, .22, .4, .65, 1.)]; Ls = [arb(x) for x in BD]
    def ab5(M): return arb_mat(5, 5, [up(x) for x in M.entries()])
    def maj(P, L): return sum((ab5(x)*L**j for j, x in enumerate(P)), arb_mat(5, 5))          # sum_j Lam^j |P_j|
    def const(x): return arb_mat(5, 5, [x]*25)
    def rest(k, L):                                 # orders > 24 in the step h: coefficients of (1-x/rho)^(-aU rho) exp(L x) bounded by Cauchy on |x| = r1, best of eight r1
        a, rho, hh = arb(float(d['aU'][k])), arb(float(d['rho'][k])), arb(float(h[k])); v = []
        for y in ('9/10', '4/5', '7/10', '3/5', '1/2', '2/5', '3/10', '1/4'):
            y = q(y); r1 = rho*y; u = hh/r1
            if bool(u < q('9/10')): v.append(up((-(1-y).log()*a*rho+L*r1).exp()*u**(N1+1)/(1-u)))
        return min(v, key=float)
    def pstep(k):                                   # one step: T = sum_{j<=top} lam^j C_j + E, E = dropped powers + Taylor remainder
        top = 6; mx = [float(np.max(abs(mid[k, j])+rad[k, j]))*Lam**j for j in range(J+1)]
        while top < J and sum(mx[top+1:]) > 1e-18: top += 1
        C = [arb_mat(5, 5, [arb(float(a), float(b)) for a, b in zip(mid[k, j].ravel(), rad[k, j].ravel())]) for j in range(top+1)]
        return C, [const(up(rest(k, Ls[b])+sum(mx[j]*(BD[b]/Lam)**j for j in range(top+1, J+1))*1.001)) for b in range(5)]
    while k < ke:
        z0 = z[k]; P, eP = pstep(k); L0 = h[k]; k += 1
        while k < ke and L0+h[k] <= .0205:
            S_, eS = pstep(k); L0 += h[k]; k += 1; N = [arb_mat(5, 5) for _ in range(len(P)+len(S_)-1)]
            for i, a in enumerate(S_):
                for j, b in enumerate(P): N[i+j] = N[i+j]+a*b
            eP = [ab5(s_*maj(P, l_)+maj(S_, l_)*p_+s_*p_) for s_, p_, l_ in zip(eS, eP, Ls)]    # |(S+E_S)(P+E_P) - S P| for |lam| <= Lam
            if len(N) > J+1: eP = [ab5(p_+maj(N[J+1:], l_)*l_**(J+1)) for p_, l_ in zip(eP, Ls)]
            P = N[:J+1]
        top = len(P)-1
        while top > 4 and sum(float(big([up(x) for x in P[j].entries()]))*Lam**j for j in range(top, len(P))) < 1e-14: top -= 1
        if top+1 < len(P): eP = [ab5(p_+maj(P[top+1:], l_)*l_**(top+1)) for p_, l_ in zip(eP, Ls)]; P = P[:top+1]
        mi = np.array([[float(x.mid()) for x in M.entries()] for M in P]); qu = 2.**np.floor(np.log2(2e-14/Lam**np.arange(len(P))))[:, None]; mi = np.round(mi/qu)*qu      # fewer digits, the difference goes into E
        ra = [maj([M-arb_mat(5, 5, [arb(float(y)) for y in r]) for M, r in zip(P, mi)], l_) for l_ in Ls]; eP = [ab5(p_+r_) for p_, r_ in zip(eP, ra)]      # radii of the real coefficients
        G_.append((z0, mi, np.array([[float(x) for x in p_.entries()] for p_ in eP])*1.0000001, float(big(list(ra[-1].entries()))))); jm = max(jm, top+1)
    up32 = lambda x: np.nextafter(np.asarray(x, dtype=np.float32), np.float32(np.inf)); dn32 = lambda x: np.nextafter(np.asarray(x, dtype=np.float32), np.float32(-np.inf)); n = len(G_); zend = z[ke] if ke < m else float(d['Z1'])
    MI = np.zeros((jm, 25, n)); ln_ = [len(g[1]) for g in G_]
    for i, g in enumerate(G_): MI[:len(g[1]), :, i] = g[1]
    np.savez_compressed(fil, z0=[g[0] for g in G_], ln=ln_, mid=np.moveaxis(MI[..., None].view(np.uint8), -1, 0), err=up32([g[2] for g in G_]), Lam=Lam, bands=np.array(BD)*(1-1e-12), ke=ke, zend=zend, z=z, h=h, dist=up32(dist), cells=np.column_stack([up32(c[:, :8]), dn32(c[:, 8:])]), Kstr=d['Kstr'], temp=d['temp'], y1=y1, a1=float(d['a1']), Z1=float(d['Z1']))
    pr('MATRICES BUILT: groups', n, 'cut at z =', zend, 'largest complex error for the five bounds of |lam|', ['%.1e' % max(g[2][b].max() for g in G_) for b in range(5)], 'part from real radii %.1e' % max(g[3] for g in G_), 'Lam %.2f' % Lam, 'powers', jm, 'file kB', os.path.getsize(fil)//1024)
    print('peakMB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)); sys.exit(0)
ctx.dps = 30; assert Lam <= float(d['Lam']); ke = int(d['ke']); zend = float(d['zend']); groups = []; ln_, MI, ER, zg = d['ln'], np.ascontiguousarray(np.moveaxis(d['mid'], 0, -1)).view(np.float64)[..., 0].copy(), d['err'].astype(float), d['z0']
if 'damage' in sys.argv: s_ = (zg > .4) & (zg < 1.); MI[:, 8, s_] *= -1; print('damaged groups', s_.sum())      # entry (p, m) reversed on 0.6 ms
for i, n in enumerate(ln_):
    mi = MI[:n, :, i]; C = [acb_mat(5, 5, [acb(float(a)) for a in x]) for x in mi]
    groups.append((C, mi.reshape(n, 5, 5).copy(), [[ball(arb(float(x))) for x in r] for r in ER[i]], (abs(mi)*1.0000001).reshape(n, 5, 5)))
pr('groups', len(groups), 'cut at z =', zend, '|lam| <=', [round(float(x), 1) for x in d['bands']]); del MI; bands = d['bands']
Dm = max(dist[ke:].max() if ke < m else 0, dR)*1.5; assert Dm < float(r0); NR = (float(rowmax(arb_mat(matA(g0, G0, F0, gam0, KB))))+float(rowmax(M)/r0)*Dm)*1.0001; eta1 = float(H)*2**.5*y1*1.001
assert np.exp(NR*h.max()) < 1.5; intR = (sum(dist[k]*h[k]*np.exp(NR*h[k]) for k in range(ke, m))+dR/(float(kap)-2*eta1))*1.0001; intL = dL/(.98*float(mu0))*1.001
ctx.dps = 30; Kb = KB; Aball = lambda lam: acb_mat(5, 5, [acb(x) for r in matA(g0, G0, F0, gam0, Kb, lam) for x in r]); Mab = arb_mat([[M[i, j]/r0 for j in range(5)] for i in range(5)])
def abm(X): return arb_mat(5, 5, [up(x) for x in X.entries()])
def rest_frame(lam):                                # growing exponent mu(lam), basis Q=[P,b1..b4], constants of the perturbation argument
    lc_ = acb(lam.real.mid(), lam.imag.mid()); K = Kb; mu = K/2+(K*K/4+K*(lc_+g0)).sqrt()
    ch = lambda mu, lam: mu*mu/K-mu-lam-g0-sum(G0[i]*F0[i]/(mu+lam+gam0[i]) for i in range(3)); dch = lambda mu, lam: 2*mu/K-1+sum(G0[i]*F0[i]/(mu+lam+gam0[i])**2 for i in range(3))
    for _ in range(6): mu = mu-ch(mu, lc_)/dch(mu, lc_); mu = acb(mu.real.mid(), mu.imag.mid())
    r = up((lam-lc_)/dch(mu, lc_))*q('6/5')+arb(10)**(-24)
    for _ in range(30):
        mb = mu+acb(ball(up(r)), ball(up(r))); nw = mu-ch(mu, lam)/dch(mb, lam)
        if bool(up((nw-mu).real) < r) and bool(up((nw-mu).imag) < r): break
        r = r*q('5/4')
    else: raise RuntimeError('mu')
    mu = nw; w = [mu+lam+x for x in gam0]; P = [acb(1), mu/SC[1]]+[F0[i]/SC[2+i]/w[i] for i in range(3)]; l = [(mu-K)/SC[1], acb(1)]+[K*G0[i]*SC[2+i]/SC[1]/w[i] for i in range(3)]
    z_ = acb(0); cols = [P, [acb(1), -l[0], z_, z_, z_]]+[[z_, -l[2+i]]+[acb(1) if j == i else z_ for j in range(3)] for i in range(3)]; Q = acb_mat(5, 5, [cols[j][i] for i in range(5) for j in range(5)]); Qi = Q.inv()
    B = Qi*Aball(lam)*Q; ln = big([(B[i, i]-mu).real.upper()+sum((up(B[i, j])+up(B[j, i]) for j in range(1, 5) if j != i), arb(0))/2 for i in range(1, 5)]); assert bool(ln < 0), ('lognorm', float(ln))
    return mu, P, l, Q, fro(abm(Qi)*Mab*abm(Q)), sum((x*y for x, y in zip(l, P)), acb(0)), Qi
def rad5(M): return arb_mat(M.nrows(), M.ncols(), [up(x) for x in M.entries()])
def evans(lc, r):
    """ball containing D~(lam) exp(-N (lam-lc)) for all |lam-lc| <= r, N = sum of nu_k (returned); D~ = Evans function times positive constants and exp(mu(lam) length)"""
    lamc = acb(lc.real, lc.imag); mu, P, l, Q, cl, lP, Qi = rest_frame(lamc+acb(ball(arb(r)), ball(arb(r)))); aQ = abm(Q); er = (cl*arb(intL)).exp()-1; ra = arb(r); ar = (abs(lc)+r)*1.0000001; Ntot = 0j; ib = int(np.searchsorted(bands, ar)); assert ib < 5 and ar <= bands[ib]
    Ph = acb_mat(5, 1, [acb(x.real.mid(), x.imag.mid()) for x in P]); E = arb_mat(5, 1, [up(up(x-Ph[i, 0])+sum((aQ[i, j] for j in range(5)), arb(0))*er) for i, x in enumerate(P)])
    # moving frame [Phi, ker psi], psi = growing solution of the adjoint equation run backwards (floating choice; every inverse is enclosed)
    Tfl = []; psi = [np.array([complex(x) for x in l])]
    for C, Cf, _, Ca in groups:
        X = Cf[-1].astype(complex)
        for Y in Cf[-2::-1]: X = X*lc+Y
        Tfl.append(X)
    for X in Tfl[::-1]: p_ = psi[-1]@X; psi.append(p_/np.linalg.norm(p_))
    psi = psi[::-1]
    def frame(f, W, ps):
        f = f/np.linalg.norm(f); W = W/np.linalg.norm(W, axis=0); W = W-np.outer(f, ps@W)/(ps@f); Qx, _ = np.linalg.qr(W); return np.column_stack([f, Qx])
    fp = np.array([complex(x) for x in Ph.entries()]); Bf = frame(fp, np.linalg.svd(psi[0][None, :])[2].conj().T[:, 1:], psi[0]); B = acb_mat(5, 5, [acb(complex(x)) for x in Bf.ravel()]); E = rad5(B.inv())*E
    for ig, (C, Cf, Er, Ca) in enumerate(groups):
        t0_ = C[-1]; t1 = acb_mat(5, 5)
        for X in reversed(C[:-1]): t1 = t1*lamc+t0_; t0_ = t0_*lamc+X
        t0_ = t0_+acb_mat(5, 5, [acb(x, x) for x in Er[ib]])           # E(lam): real and imaginary part
        jj = np.arange(len(Ca)); T2 = np.tensordot(jj*(jj-1)*ar**np.maximum(jj-2, 0), Ca, 1)*r*r/2*1.000001
        n0 = t0_*Ph; n1 = t1*Ph; f0 = np.array([complex(x) for x in n0.entries()]); f1 = np.array([complex(x) for x in n1.entries()]); wt = np.array([float(x) for x in E.entries()])[1:]; W = Tfl[ig]@Bf[:, 1:]; W = W*np.maximum(wt/wt.max(), 1e-10); Bf = frame(f0, W[:, np.argsort(-np.linalg.norm(W, axis=0))], psi[ig+1]); x_ = np.linalg.solve(Bf, np.column_stack([f0, f1])); nu = complex(x_[0, 1]/x_[0, 0]); an = abs(nu)*1.0000001; ex = np.exp(an*r)*1.0000001; e2 = (an*r)**2/2*ex
        G1 = t1-t0_*acb(nu); A0 = rad5(t0_); A1 = rad5(t1); R2 = arb_mat(5, 5, [arb(float(x)) for x in (T2*ex).ravel()])+A1*arb(an*r*r)+(A0+A1*ra)*arb(e2)
        TB = t0_*B; Bn = acb_mat(5, 5, [acb(complex(x)) for x in Bf.ravel()]); Bi = Bn.inv(); aBi = rad5(Bi)
        Pn = acb_mat(5, 1, [acb(x.real.mid(), x.imag.mid()) for x in n0.entries()])
        E = rad5(Bi*TB)*E+(rad5(Bi*(G1*B))*E+rad5(Bi*(G1*Ph)))*ra+aBi*(R2*(rad5(Ph)+rad5(B)*E)+rad5(n0-Pn)); sc = arb(2)**(-int(np.log2(abs(f0).max()))); Ph = Pn*acb(sc); E = rad5(E*sc); B = Bn; Ntot += nu
    v = Ph+B*acb_mat(5, 1, [acb(ball(x), ball(x)) for x in E.entries()]); a = sum((x*v[i, 0] for i, x in enumerate(l)), acb(0))/lP; co = Qi*v; nv = sum((up(x)**2 for x in co.entries()), arb(0)).sqrt(); er = up(nv*((cl*arb(intR)).exp()-1))
    return a+acb(ball(er), ball(er)), Ntot, float(cl*arb(intR))
def rel(D): return float(up(D-acb(D.real.mid(), D.imag.mid())))/abs(complex(D))
def peak(): print('peakMB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3))
if mode == 'sign':
    s_ = []
    for x in (-.02, .02):
        D, N, th = evans(complex(x, 0), 0); s_.append(1 if bool(D.real > 0) else -1 if bool(D.real < 0) else 0); print('lam %+.2f  D~ in %s  sign %+d' % (x, D.real.str(4), s_[-1]))
    print('SIGN CHANGE AT 0: '+('yes' if s_ == [-1, 1] else 'NO')); peak(); sys.exit(0 if s_ == [-1, 1] else 1)
tot = R2+(R1+df)+R2; corners = [R2, R2+R1+df, tot]
def lam_of(s): return complex(-df, s) if s <= corners[0] else complex(s-R2-df, R2) if s <= corners[1] else complex(R1, tot-s)
if mode == 'floating':
    with open(sys.argv[3], 'w') as f_:
        for s_ in sorted(set(np.concatenate([np.linspace(0, 1, 60)**2*12, np.linspace(12, tot, 400), corners]))):
            lam = lam_of(s_); mu, P, l, Q, cl, lP, Qi = rest_frame(acb(lam)); v = np.array([complex(x) for x in P]); lg_ = 0j
            for C, Cf, _, Ca in groups:
                X = Cf[-1].astype(complex)
                for Y in Cf[-2::-1]: X = X*lam+Y
                v = X@v; n_ = np.linalg.norm(v); v = v/n_; lg_ += np.log(n_)
            D = np.dot([complex(x) for x in l], v)/complex(lP); D = D*np.exp(lg_-complex(mu)*(zend-z[0])); f_.write('%.6f %.6f %.6f %.8e %.8e\n' % (s_, lam.real, lam.imag, D.real, D.imag))
    peak(); sys.exit(0)
x = 0.; hs = .03; nb = nok = 0; worst = 0; out = open(sys.argv[4], 'w')
def put(s0, s1):
    lc = lam_of((s0+s1)/2); r = max(abs(lam_of(s0)-lc), abs(lam_of(s1)-lc))*1.0000001+(1e-12 if s1 > s0 else 0)
    if (abs(lc)+r)*1.0000001 > bands[-1]: return 9.         # the matrices are valid for |lam| <= Lam only: smaller box
    D, N, th = evans(lc, r); rr = rel(D)
    if rr <= .8: c_ = complex(D); e_ = lam_of(s1); out.write('%.12f %.12f %r %r %.4e %r %r %r %r %r %r\n' % (s0, s1, c_.real, c_.imag, rr*1.0001, float(N.real), float(N.imag), float(lc.real), float(lc.imag), float(e_.real), float(e_.imag))); out.flush()
    return rr
assert put(0., 0.) <= .8; nok += 1
while x < tot:
    nx = min([x+hs, tot]+[c_ for c_ in corners if c_ > x+1e-12]); rr = put(x, nx); nb += 1
    if rr > .8 or rr != rr: hs = (nx-x)*.55; assert hs > 1e-7; continue
    nok += 1; worst = max(worst, rr); x = nx; hs = min(hs*min(1.4, .62/max(rr, .05)), 8.)
    if nb % 40 == 0: pr('s = %.3f of %.3f' % (x, tot), 'boxes', nok, 'evaluations', nb, 'step %.3f' % hs)
assert put(tot, tot) <= .8; nok += 1; pr('CONTOUR COVERED: length', tot, 'boxes', nok, 'worst relative radius %.3f' % worst); peak()
