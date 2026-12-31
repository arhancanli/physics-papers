"""Ball arithmetic (python-flint) for the travelling-wave ODE of Hodgkin and Huxley 1952: field on complex boxes, start on the unstable
manifold, validated Taylor steps with moving frames, transfer matrices T_k(lam) as polynomials in lam, block at rest.
Scaled coordinates xi = X/SC. Linearisation: u'=p, p'=K(p+(lam+g)u+sum G_i w_i), w_i'=F_i u-(gam_i+lam)w_i."""
from hhflow import *
from flint import acb, acb_mat
import numpy as np
SC = [arb(1), arb(16), arb(1)/64, arb(1)/64, arb(1)/64]; N1 = 24
SCf = np.array([float(x) for x in SC])
def ball(r): return arb(0, r)                       # [-r, r], r an arb upper bound
def up(x): return x.abs_upper() if isinstance(x, (arb, acb)) else arb(x).abs_upper()
def big(it): return max(it, key=float)
FAC = [1]
for _k in range(1, 48): FAC.append(FAC[-1]*_k)
def Eser(x):                                        # E=(e^x-1)/x and E' on a ball, |x|<=1.5: value at the centre + Taylor majorant times radius
    m = acb(x.real.mid(), x.imag.mid()); r = up(x-m); X = up(up(m)+r); e = d = acb(0); d1 = d2 = arb(0)
    for k in range(42, -1, -1): e = e*m+arb(1)/FAC[k+1]
    for k in range(42, 0, -1): d = d*m+arb(k)/FAC[k+1]; d1 = d1*X+arb(k)/FAC[k+1]
    for k in range(42, 1, -1): d2 = d2*X+arb(k*(k-1))/FAC[k+1]
    t = arb(3)/2; t = up(t**40*4000/FAC[43]); s1, s2 = up((d1+t)*r+t), up((d2+t)*r+t); return e+acb(ball(s1), ball(s1)), d+acb(ball(s2), ball(s2))
def xe(x):                                          # x/(e^x-1) and its derivative
    thin = float(x.real.rad())+float(x.imag.rad()) < 1e-6
    if bool(up(x) < q('3/2')) and not (thin and bool(x.abs_lower() > q('1/4'))): e, d = Eser(x); i = 1/e; return i, -d*i*i
    i = 1/(x.exp()-1); return x*i, i-x*(1+i)*i      # e^x/(e^x-1) = 1+i
def field(U, K, phi, C):                            # U: 5 acb; returns f(5), g, G(3), F(3), gam(3)
    V, W, n, m, h = U; an, dan = xe(1-V/10); am, dam = xe(q('5/2')-V/10)
    an, dan = phi*an/10, -phi*dan/100; am, dam = phi*am, -phi*dam/10
    ah = phi*7*(-V/20).exp()/100; bn = phi*(-V/80).exp()/8; bm = 4*phi*(-V/18).exp(); bh = 1/((3-V/10).exp()+1)
    dah, dbn, dbm, dbh = -ah/20, -bn/80, -bm/18, phi*bh*(1-bh)/10; bh = phi*bh
    n3 = n*n*n; m2h = m*m*h; m3 = m*m*m; vk, vn = V-C.VK, V-C.VNa; g = C.gK*n3*n+C.gNa*m3*h+C.gl
    I = C.gK*n3*n*vk+C.gNa*m3*h*vn+C.gl*(V-C.Vl); w = (n, m, h); a = (an, am, ah); gam = (an+bn, am+bm, ah+bh)
    return ([W, K*(W+I)]+[a[i]-gam[i]*w[i] for i in range(3)], g, (4*C.gK*n3*vk, 3*C.gNa*m2h*vn, C.gNa*m3*vn),
            [x*(1-y)-z*y for x, y, z in ((dan, n, dbn), (dam, m, dbm), (dah, h, dbh))], gam)
def matA(g, G, F, gam, K, lam=0):                   # scaled matrix
    z = arb(0); M = [[z]*5 for _ in range(5)]; M[0][1] = SC[1]; M[1][0] = K*(g+lam)/SC[1]; M[1][1] = K
    for i in range(3): M[1][2+i] = K*G[i]*SC[2+i]/SC[1]; M[2+i][0] = F[i]/SC[2+i]; M[2+i][2+i] = -(gam[i]+lam)
    return M
def restball(s):                                    # interval Newton for the scalar equation of rest, then the gates
    def Gf(V):
        n, m, h = [x/(x+y) for x, y in s.rates(V)]; return s.gK*n**4*(V-s.VK)+s.gNa*m**3*h*(V-s.VNa)+s.gl*(V-s.Vl)
    v = s.rest()[0]; e = arb(10)**(-(ctx.dps-25)); X = v+ball(up(e)); r = [x/(x+y) for x, y in s.rates(X)]
    f, g, G, F, gam = field([acb(X), acb(0)]+[acb(x) for x in r], s.K, s.phi, s); d = (g+sum(G[i]*F[i]/gam[i] for i in range(3))).real
    Y = v-Gf(v)/d; assert bool(up(Y-v) < e); return [Y, arb(0)]+[x/(x+y) for x, y in s.rates(Y)]
def eigen(s, R):                                    # rigorous eigenvectors at rest (real form); column 0 growing
    f, g, G, F, gam = field([acb(x) for x in R], s.K, s.phi, s); A = matA(g, G, F, gam, s.K); M = acb_mat(5, 5, [acb(x) for r in A for x in r])
    ev, Rv = M.eig(right=True, algorithm='rump'); idx = sorted(range(5), key=lambda i: -float(ev[i].real)); g0 = idx[0]
    pr = [i for i in idx if abs(float(ev[i].imag.mid())) > 1e-6]; re = [i for i in idx[1:] if i not in pr]
    def col(i, j=None): c = [Rv[r, i] for r in range(5)]; j = big(range(5)) if j is None else j; return c
    def nrm(i): c = col(i); j = max(range(5), key=lambda r: float(up(c[r]))); return [x/c[j] for x in c]
    c = col(g0); C = [[(x/c[0]).real for x in c]]; lam = [ev[g0].real]; c = nrm(pr[0]); C += [[x.real for x in c], [x.imag for x in c]]; lam += [ev[pr[0]].real, ev[pr[0]].imag]
    for i in re: C.append([x.real for x in nrm(i)]); lam.append(ev[i].real)
    return arb_mat([[C[j][i] for j in range(5)] for i in range(5)]), lam, A
def schwarz(s, R, r0):                              # |A(R+SC xi)-A(R)|_ij <= M_ij |xi|_inf/r0 for |xi|_inf <= r0 (Schwarz lemma)
    f, g, G, F, gam = field([acb(x) for x in R], s.K, s.phi, s); A = matA(g, G, F, gam, s.K)
    f, g, G, F, gam = field([acb(x)+acb(ball(up(c*r0)), ball(up(c*r0))) for x, c in zip(R, SC)], s.K, s.phi, s); B = matA(g, G, F, gam, s.K)
    return [[up(B[i][j]-A[i][j]) if (i, j) not in ((0, 1), (1, 1)) else arb(0) for j in range(5)] for i in range(5)]
def ab(M): return arb_mat(5, 5, [up(x) for x in M.entries()])
def fro(M): return up(sum((up(x)**2 for x in M.entries()), arb(0)).sqrt())
def rowmax(M): return big([up(sum((up(M[i, j]) for j in range(5)), arb(0))) for i in range(5)])
def picard(s, X, frac=.6):                          # disc |zeta|<=rho on which every orbit from the box X stays in U
    Xc = [acb(x) for x in X]; f, g, G, F, gam = field(Xc, s.K, s.phi, s); fl = np.array([float(up(x/c)) for x, c in zip(f, SC)])
    Aa = np.array([[float(up(x)) for x in r] for r in matA(g, G, F, gam, s.K)]); rho = float(frac/max(abs(np.linalg.eigvals(Aa))))
    for _ in range(12):
        r = np.linalg.solve(np.eye(5)-1.12*rho*Aa, 1.12*rho*fl)+1e-200
        for _ in range(3):
            U = [x+acb(ball(up(arb(float(t))*c)), ball(up(arb(float(t))*c))) for x, t, c in zip(Xc, r, SC)]; fU = field(U, s.K, s.phi, s)
            sup = [up(up(y/c)*arb(rho)) for y, c in zip(fU[0], SC)]
            if all(bool(a < arb(float(t))) for a, t in zip(sup, r)): return rho, r, matA(*fU[1:], s.K), up(fU[0][1]/s.K/SC[1])
            r = np.array([max(1.1*float(a), float(t)) for a, t in zip(sup, r)])
        rho *= .75
    raise RuntimeError('picard')
def lin_coeffs(s, X, n):                            # Taylor coefficients of g, G_i, F_i, gam_i along orbits from the box X
    s.series(X, n); ph = s.phi; z = arb(0); r = range(n+1); d = lambda k: 1 if k == 0 else 0
    n3 = [conv(s.n2, s.n, k) for k in r]; m2h = [conv(s.m2, s.h, k) for k in r]; g = [s.gK*s.n4[k]+s.gNa*s.mh[k]+s.gl*d(k) for k in r]
    G = [[4*s.gK*(conv(n3, s.V, k)-s.VK*n3[k]) for k in r], [3*s.gNa*(conv(m2h, s.V, k)-s.VNa*m2h[k]) for k in r], [s.gNa*(conv(s.m3, s.V, k)-s.VNa*s.m3[k]) for k in r]]
    def dal(al, E, c):                              # alpha' = (-c + alpha (E+1)/10)/E
        y = []
        for k in r: t = (conv(al, E, k)+al[k])/10-c*d(k); y.append((t-(conv(E, y+[z], k, 1) if k else 0))/E[0])
        return y
    bh2 = [conv(s.bh, s.bh, k) for k in r]; da = [dal(s.an, s.En, arb(1)/100), dal(s.am, s.Em, arb(1)/10), [-7*s.b4[k]/2000 for k in r]]
    db = [[-s.b[k]/640 for k in r], [-4*s.c[k]/18 for k in r], [(s.bh[k]-bh2[k])/10 for k in r]]
    F = [[ph*(da[i][k]-conv([x+y for x, y in zip(da[i], db[i])], w, k)) for k in r] for i, w in enumerate((s.n, s.m, s.h))]
    return g, G, F, [s.gn[:n+1], s.gm[:n+1], s.gh[:n+1]]
def transfer(s, co, h, jmax):                       # T(lam)=sum_j lam^j C_j, exact Taylor part up to order N1 in zeta
    g, G, F, gam = co; K = s.K; hh = arb(h); pw = [hh**i for i in range(N1+1)]; z = arb(0)
    a10 = [K*x/SC[1] for x in g]; a1 = [[K*x*SC[2+i]/SC[1] for x in G[i]] for i in range(3)]; ai = [[x/SC[2+i] for x in F[i]] for i in range(3)]
    Cj = [arb_mat(5, 5) for _ in range(jmax+1)]; k1 = K/SC[1]
    for col in range(5):
        prev = None
        for j in range(jmax+1):
            y = [[z]*(N1+1) for _ in range(5)]
            if j == 0: y[col][0] = arb(1)
            for i in range(max(0, j-1), N1):
                t = conv(a10, y[0], i)+K*y[1][i]+conv(a1[0], y[2], i)+conv(a1[1], y[3], i)+conv(a1[2], y[4], i)
                w = [conv(ai[l], y[0], i)-conv(gam[l], y[2+l], i) for l in range(3)]
                if prev: t += k1*prev[0][i]; w = [w[l]-prev[2+l][i] for l in range(3)]
                y[0][i+1] = SC[1]*y[1][i]/(i+1); y[1][i+1] = t/(i+1)
                for l in range(3): y[2+l][i+1] = w[l]/(i+1)
            for r in range(5): Cj[j][r, col] = sum(map(mul, y[r], pw), z)
            prev = y
    return Cj
def kcol(s, co, h, aU, rho, fK):                    # enclosure of d Phi_h/dK (scaled): y' = A y + b, y(0)=0, b = (0, W'/K, 0,0,0); s.W still holds the series of lin_coeffs
    g, G, F, gam = co; K = s.K; hh = arb(h); z = arb(0); y = [[z]*(N1+1) for _ in range(5)]; b = [(i+1)*s.W[i+1]/K/SC[1] for i in range(N1)]
    a10 = [K*x/SC[1] for x in g]; a1 = [[K*x*SC[2+i]/SC[1] for x in G[i]] for i in range(3)]; ai = [[x/SC[2+i] for x in F[i]] for i in range(3)]
    for i in range(N1):
        t = conv(a10, y[0], i)+K*y[1][i]+conv(a1[0], y[2], i)+conv(a1[1], y[3], i)+conv(a1[2], y[4], i)+b[i]; w = [conv(ai[l], y[0], i)-conv(gam[l], y[2+l], i) for l in range(3)]
        y[0][i+1] = SC[1]*y[1][i]/(i+1); y[1][i+1] = t/(i+1)
        for l in range(3): y[2+l][i+1] = w[l]/(i+1)
    e = ball(up(tail(aU, rho, h, arb(0), arb(1))*arb(rho)*4*fK)); return arb_mat(5, 1, [horner(p, hh)+e for p in y])
def tail(aU, rho, h, Lam, a1):                      # orders > N1 of the majorant (1-x/rho)^(-aU rho) exp(Lam a1 x)
    r1 = arb(rho)*7/10; t = arb(h)/r1; return up(((arb(10)/3).log()*aU*arb(rho)+Lam*a1*r1).exp()*t**(N1+1)/(1-t))
def qr_frame(M):                                    # floating frame: columns ordered by size, orthonormalised
    M = M/np.max(abs(M)); o = np.argsort(-np.linalg.norm(M, axis=0)); Q, _ = np.linalg.qr(M[:, o]/np.linalg.norm(M[:, o], axis=0)); return Q
def grow(s, R, m0):                                 # growing exponent by interval Newton on mu^2/K = mu + g + sum G_i F_i/(mu+gam_i); eigenvector (1, mu, F_i/(mu+gam_i))
    f, g, G, F, gam = field([acb(x) for x in R], s.K, s.phi, s); g = g.real; GF = [(x*y).real for x, y in zip(G, F)]; gam = [x.real for x in gam]; K = s.K
    ch = lambda m, K: m*m/K-m-g-sum((a/(m+b) for a, b in zip(GF, gam)), arb(0)); dc = lambda m, K: 2*m/K-1+sum((a/(m+b)**2 for a, b in zip(GF, gam)), arb(0)); m = m0.mid(); Km = K.mid()
    for _ in range(12): m = (m-ch(m, Km)/dc(m, Km)).mid()
    r = up(ch(m, K)/dc(m, K))*2+arb(10)**(-(ctx.dps-20)); M = m+ball(up(r)); Y = m-ch(m, K)/dc(M, K); assert bool(up(Y-m) < r) and M.overlaps(m0)
    dm = Y*Y/K/K/dc(Y, K); return Y, [arb(1), Y]+[(F[i].real)/(Y+gam[i]) for i in range(3)], [arb(0), dm]+[-(F[i].real)*dm/(Y+gam[i])**2 for i in range(3)]
def rest_data(s):
    R = restball(s); S, lam, A = eigen(s, R); lam[0], P1, dP1 = grow(s, R, lam[0]); S = arb_mat(5, 5, [P1[i]/SC[i] if j == 0 else S[i, j] for i in range(5) for j in range(5)]); r0 = arb(1)/8; M = arb_mat(schwarz(s, R, r0)); Si = S.inv(); nS = rowmax(S)
    kap = -big((lam[1], lam[3], lam[4])); H = up(fro(ab(Si)*M*ab(S))*nS/r0); return dict(s=s, R=R, S=S, Si=Si, lam=lam, M=M, r0=r0, nS=nS, kap=kap, H=H, P1=P1, dP1=dP1)
def start_lemma(o, a0):                             # C with |y|<=C a^2 on the unstable manifold for 0<a<=a0 (X=R+SC S(a,y), |y| Euclidean)
    H, kap, nS, mu = o['H'], o['kap'], o['nS'], o['lam'][0]; C = up(2*H/(2*mu+kap)); x = 1+C*a0
    assert bool(H*x*x*(1+2*C*a0) < (kap+2*mu)*C) and bool(kap > 0) and bool(nS*a0*x < o['r0']) and bool(H*x*x*a0 < mu/100); return C
def wu_series(o, a0, N):                            # orbit on the unstable manifold at sigma=a0: X=sum_{k<=N} P_k sigma^k + e, true Taylor coefficients in balls
    s, R, S, Si, lam = o['s'], o['R'], o['S'], o['Si'], o['lam']; mu = lam[0]; A = s.jac(R)
    s.start(R, N); s.jV = [arb(0)]*(N+2); s.En = [arb(0)]*(N+2); s.Em = [arb(0)]*(N+2); s.Eh = [arb(0)]*(N+2); s.coef(0); C = (s.V, s.W, s.n, s.m, s.h)
    for i, a in enumerate(C): a[1] = SC[i]*S[i, 0]
    s.coef(1)
    for k in range(2, N+1):
        f = s.coef(k); x = arb_mat([[(k*mu if i == j else 0)-A[i][j] for j in range(5)] for i in range(5)]).solve(arb_mat([[y] for y in f]))
        for i, a in enumerate(C): a[k] = x[i, 0]
        s.coef(k)
    P = [a[:N+1] for a in C]; s1 = arb(1)/16; D = acb(ball(s1), ball(s1)); U = []; dU = []    # defect on the disc |sigma|<=1/16, orders <= N vanish exactly
    for p in P:
        v = acb(0); w = acb(0)
        for k in range(N, -1, -1): v = v*D+p[k]; w = w*D+k*p[k]
        U.append(v); dU.append(mu*w)
    f = field(U, s.K, s.phi, s)[0]; Md = big([up((x-y)/c) for x, y, c in zip(dU, f, SC)])*fro(Si)*arb(5).sqrt(); r = arb(a0)/s1
    e = up(Md*r**(N+1)/(1-r)/(N*mu-1)); nS = o['nS']; assert bool(o['H']*4*a0 < 1)
    return [horner([p[0], arb(0)]+p[2:], arb(a0))+c*ball(up(nS*e)) for p, c in zip(P, SC)], float(e)      # order 1 is left out: added by run()
def run(Kball, temp, Z1, amp10, want_poly=False, log=print, zs=1e-14, stop=None):
    """transport the unstable manifold from a=10^-amp10 to the time Z1 (z=0 where a=1 in the linear approximation)"""
    ctx.dps = int(4.74*Z1+2*amp10+160); s = HH(Kball, temp); s0 = HH(Kball.mid(), temp); rK = up(Kball-Kball.mid()); o = rest_data(s); R, S = o['R'], o['S']; a0 = arb(10)**(-amp10); mu = float(o['lam'][0]); C = start_lemma(o, arb(10)**(-13))
    z = -amp10*np.log(10)/mu; need0 = (mu*(Z1-z)+16)/2.302585+9; X, e0 = wu_series(o, a0, int(need0/(amp10-1.3))+2); o0 = rest_data(s0); X = [x+p*a0 for x, p in zip(X, o0['P1'])]; xb = [x.mid() for x in X]; cK = arb_mat(5, 1, [(p*a0/c).mid() for p, c in zip(o['dP1'], SC)])
    B = arb_mat(5, 5, [arb(int(i == j)) for i in range(5) for j in range(5)]); E = arb_mat(5, 1, [ball(up(up((x-y)/c)+rK*up(p*a0/c-cK[i, 0]))) for i, (x, y, c, p) in enumerate(zip(X, xb, SC, o['dP1']))]); log('start error %.2e, box %.2e, need 1e-%.1f' % (e0, max(float(up(x)) for x in E.entries()), need0))
    st = []; dXdK = np.zeros(5); nstep = 0; cells = []; Rm = [x.mid() for x in R]; pk = 0
    while z < Z1-1e-12:
        need = (mu*(Z1-z)+(16 if z < 1.8 else 0))/2.302585+9; ctx.dps = 45; BE = B*E; BE = arb_mat(5, 1, [BE[i, 0]+ball(up(rK*up(cK[i, 0]))) for i in range(5)])
        Xh = [x+c*BE[i, 0] for i, (x, c) in enumerate(zip(xb, SC))]; ctx.dps = 20; rho, r, AU, fK = picard(s, Xh)
        aU = big([up(sum((up(x) for x in row), arb(0))) for row in AU]); ctx.dps = 45; h = min(rho/6.5, Z1-z); v, w = float(xb[0]), float(xb[1])
        while min(abs(v+w*h-10), abs(v+w*h-25)) < .35*h*abs(w): h *= .85
        h = float(round(h*2**44)/2**44); qh = h/rho; N = max(8, int((need+np.log10(max(r)))/-np.log10(qh))+2)
        ctx.dps = int(need+25+N*max(.35, .1+np.log10(3*h*abs(w)/min(abs(v-10), abs(v-25))))); c = s0.series(xb, N); hh = arb(h); new = [horner(p, hh) for p in c]; qb = hh/arb(rho); qb = up(qb**(N+1)/(1-qb))
        new = [x+ball(up(arb(float(t))*k*qb)) for x, t, k in zip(new, r, SC)]; xn = [x.mid() for x in new]
        loc = [up((x-y)/k) for x, y, k in zip(new, xn, SC)]; ctx.dps = 45; co = lin_coeffs(s, Xh, N1); yK = kcol(s, co, h, aU, rho, fK)
        dist = float(up(sum((up((x-y)/k) for x, y, k in zip(Xh, R, SC)), arb(0)))); keep = want_poly and (dist > zs or st)
        Cj = transfer(s, co, h, N1 if keep else 0); T0 = Cj[0]+arb_mat(5, 5, [ball(tail(aU, rho, h, arb(0), arb(1)))]*25); TB = T0*B; cn = T0*cK+yK; cK = arb_mat(5, 1, [x.mid() for x in cn.entries()]); loc = arb_mat(5, 1, [ball(up(x+rK*up(cn[i, 0]-cK[i, 0]))) for i, x in enumerate(loc)])
        Tf = np.array([[float(T0[i, j]) for j in range(5)] for i in range(5)]); wt = np.array([max(float(up(E[i, 0])), 1e-290) for i in range(5)]); wt = np.maximum(wt/wt.max(), 1e-12)
        Q = qr_frame(np.array([[float(TB[i, j]) for j in range(5)] for i in range(5)])*wt); Bn = arb_mat(5, 5, [arb(float(x)) for x in Q.ravel()]); Bi = Bn.inv()
        En = (Bi*TB)*E+Bi*loc
        if keep:
            Hh = hh*arb('0.5 +/- 0.5'); q9 = (h/rho)**9/(1-h/rho)*1.001; Kf, S1 = float(s.K.lower()), 16.; e = [[float(up(x)) for x in row] for row in AU]
            hi = [float(up(horner(x[:9], Hh))) for x in (*co[1], *co[2])]; lo = [float(horner(x[:9], Hh).lower()) for x in (co[0], *co[3])]
            th = [e[1][2+i]*S1*64/Kf*q9 for i in range(3)]+[e[2+i][0]/64*q9 for i in range(3)]; tl = [e[1][0]*S1/Kf*q9]+[e[2+i][2+i]*q9 for i in range(3)]
            cells.append([z, h]+[(a+b)*1.0000001 for a, b in zip(hi, th)]+[(a-b)*(1-1e-7) for a, b in zip(lo, tl)])
            mid = np.array([[float(x.mid()) for x in M.entries()] for M in Cj]); rad = np.array([[float(up(x-arb(float(y)))) for x, y in zip(M.entries(), mm)] for M, mm in zip(Cj, mid)])*1.0000001+1e-300
            st.append((z, h, rho, float(aU)*1.0000001, mid, rad, dist*1.0000001))
        xb, E, B = xn, arb_mat(5, 1, [ball(up(x)) for x in En.entries()]), Bn; z = z+h; nstep += 1; pk = max(pk, float(xb[0]))
        if nstep % 800 == 0: log('  step', nstep, 'z %.3f h %.5f N %d V %.6f error %.2e' % (z, h, N, float(xb[0]), max(float(up(x)) for x in E.entries())))
        if stop and stop(z, xb): break
    ctx.dps = 45; BE = B*E; d = arb_mat(5, 1, [(x-r)/c+BE[i, 0] for i, (x, r, c) in enumerate(zip(xb, R, SC))]); dXdK = np.array([float(x) for x in cK.entries()]); aK = o['Si']*cK; yy = o['Si']*d; o.update(y=arb_mat(5, 1, [yy[i, 0]+aK[i, 0]*ball(rK) for i in range(5)]), st=st, cells=cells, dXdK=dXdK, nstep=nstep, z=z, C=C, peak=pk, err=max(float(up(x)) for x in E.entries())); return o
