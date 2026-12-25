"""Second program, part 4: certificate for the core. Double precision, a-priori rounding bounds (standard model for sums, products, Cholesky).
Trial functions E x: z=r^{-1/2} w on cells of length <=.5 (1<=r<=R2), w=sum_m w_m(r) exp(i m theta), |m|<=M; Zernike functions on r<1; zero with derivative at R2.
H x = P(L E x - s g0); forms: sum_rows q_row^2 |H x|^2 - |(1-P)(L E x - s g0)|^2 >= 0, and C^2|H_1 x|^2+tau^2|H_2 x|^2 >= |z|^2, |s|^2, |W^{1/2} z|^2 (all with the cell weights W_j).
Verification: symmetric S_j with T_j + S_{j-1} - S_j >= 0 by Cholesky in scaled variables; the sum telescopes.
usage: s5_core.py SER.npz SOL.npz OUT.npz M LP R1 R2 qlo qhi mlo nlo C0 Cs CD [control]"""
import sys, time, numpy as np, resource
from fem2 import *
from weight import W, KA
ser, sol = np.load(sys.argv[1]), np.load(sys.argv[2]); M, LP = int(sys.argv[4]), int(sys.argv[5]); R1, R2, qlo, qhi = map(float, sys.argv[6:10]); mlo, nlo = int(sys.argv[10]), int(sys.argv[11]); C0, CS, CD = map(float, sys.argv[12:15])
ctl = sys.argv[15] if len(sys.argv) > 15 else ""; t0 = time.time(); U = 2.**-53
mem = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == "darwin" else 2**10)
om = float(ser["omega"]); nodes = np.r_[1, 1.25, 1.5, 1.75, np.arange(2, R2+.25, .5)]; nc = len(nodes)-1; etas = np.diff(nodes)/2; nb, nt, dp, ng = 8, 10, 18, 30; NTH = 1024
m = np.arange(-M, M+1); L_ = len(m); km = 1/(1-1j*om*m); Mo = M+LP; mo = np.arange(-Mo, Mo+1); no = len(mo)
sn, sag, sm = sol["nodes"], sol["ag"], sol["m"]; MU = sm[-1]; RS = sn[-1]; skm = 1/(1-1j*om*sm); sb = sol["b"].shape[1]
J, N = int(ser["J"]), int(ser["N"]); aj = ser["a"][:, 0]; mq = np.arange(-N, N+1); Qk = ser["Q"][:, 0]; kmq = 1/(1-1j*om*mq)
aex = lambda r: sum(c*r**-j for j, c in enumerate(aj)); ag = np.array([np.interp(r, sn, sag) if r <= RS else aex(r) for r in nodes]); phi = np.r_[0, np.cumsum(etas*(ag[1:]+ag[:-1]))]   # piecewise quadratic phase of the gauge in which u is stored
x, w = np.polynomial.legendre.leggauss(ng); T0, T1, T2 = tables(x, nb); TS = test(x, nt)
xf, wf = np.polynomial.legendre.leggauss(30); PF = test(xf, 30); sup = np.sqrt((2*np.arange(30)+1)/2)
nlo_ = 14; xc = np.cos(np.pi*(np.arange(dp+1)+.5)/(dp+1)); PC = test(xc, nlo_+1); RHO = np.array([2.5, 3, 4, 5, 6, 8, 10, 14.])
bw = (-1.)**np.arange(dp+1)*np.sin(np.pi*(np.arange(dp+1)+.5)/(dp+1)); LI = bw/(x[:, None]-xc); LI = LI/LI.sum(1)[:, None]          # interpolation from dp+1 Chebyshev points to the Gauss points
def model(F, al, j):                                      # F: gauge coefficients at the 30 points (polynomials in x). Model potential = interpolation of (part of degree <=14)*exp(i l phi); values at the Gauss points, sum of sup errors
    c = (PF*wf)@F; e_hi = (sup[nlo_+1:]@np.abs(c[nlo_+1:])); a0, a1 = ag[j], ag[j+1]; f = lambda t: phi[j]+etas[j]*(a0*(1+t)+(a1-a0)*(1+t)**2/4)
    v = (PC.T@c[:nlo_+1])*np.exp(1j*f(xc)[:, None]*al); amax = max(a0, a1); lb = np.abs(al); im = lambda r: etas[j]*(amax*(r-1/r)/2+abs(a1-a0)/4*(r*r-1/r**2)/2)      # |Im phi| on the ellipse
    S_ = np.array([(sup[:nlo_+1]*r**np.arange(nlo_+1.))@np.abs(c[:nlo_+1])*np.exp(np.minimum(lb*im(r), 600))*4*r**-dp/(r-1) for r in RHO]).min(0)
    return LI@v, float((e_hi+S_).sum())+1e-13*len(al)*21
def field(j):                                             # u and v=Ku at the 30 Gauss points of cell j, Fourier coefficients in psi
    r = nodes[j]+etas[j]*(1+xf)
    if nodes[j] < RS-1e-9:
        k = np.searchsorted(sn, nodes[j]+1e-9)-1; e = (sn[k+1]-sn[k])/2; X = (r-sn[k])/e-1; B0 = tables(X, sb)[0]
        c = np.concatenate([sol["y"][k]*np.array([[1], [e]]), sol["b"][k], sol["y"][k+1]*np.array([[1], [e]])]); z = B0@c; return r, z, z*skm, sm
    z = sum(Qk[i]*r[:, None]**-i for i in range(J+1)); return r, z, z*kmq, mq
rng = [1e9, -1e9, 0., 0.]; ur = [9., -9.]; errs = []
def th(c, ms): k = np.zeros((len(c), NTH), complex); k[:, ms % NTH] = c; return np.fft.ifft(k, axis=1).real*NTH
_n = np.arange(30); D1n, D2n = sup*_n*(_n+1)/2, sup*(_n-1)*_n*(_n+1)*(_n+2)/8; gap = max(np.diff(np.r_[-1-(1+xf[0]), xf, 1+(1-xf[-1])]))/2
def margin(F, al, et): c = np.abs((PF*wf)@F); s0, s1, s2 = c.T@sup, c.T@D1n/et, c.T@D2n/et**2; g = np.pi/NTH; gp = gap*et; return .5*(gp**2*s2.sum()+2*gp*g*(np.abs(al)*s1).sum()+g*g*(al*al*s0).sum())
def note(p, q, ph, qh, al, et):                               # ranges of f_u and f_v on the grid; a maximum of a C^1 function lies within half a mesh of a grid point: second derivatives (coefficient sums) times half mesh squared /2
    for f, F, k in ((p, ph, 0), (q, qh, 2)):
        mar = margin(F, al, et)
        if k == 0: rng[0] = min(rng[0], f.min()-mar); rng[1] = max(rng[1], f.max()+mar); rng[3] = max(rng[3], mar)
        else: rng[2] = max(rng[2], np.abs(f).max()+mar)
def note_disc():                                          # p is a polynomial of degree 88 on every diameter and in theta: values at Chebyshev points bound the maximum up to 1/cos
    r = np.cos(np.pi*(np.arange(600)+.5)/1200); fac = 1/(np.cos(88*np.pi/2400)*np.cos(88*np.pi/NTH)); nj = sol["nj"]; deg = max(abs(mm)+2*(nj[i]-1) for i, mm in enumerate(sm) if nj[i]); fa2 = 1/(np.cos(deg*np.pi/2400)*np.cos(deg*np.pi/NTH)); assert 2*deg <= 88
    for i0 in range(0, 600, 100):
        z = np.zeros((100, len(sm)), complex)
        for i, mm in enumerate(sm):
            if nj[i]: z[:, i] = sol["d"][i, :nj[i]]@zern(mm, nj[i], r[i0:i0+100]**2)[0]
        uu, vv = th(z, sm), th(z*skm, sm); _, p, q = fall(uu, vv); b_ = max(np.abs(uu-.5).max(), np.abs(vv-.5).max())*fa2; ur[0] = min(ur[0], .5-b_); ur[1] = max(ur[1], .5+b_); a_ = np.abs(p+5.42).max()*fac; rng[0] = min(rng[0], -5.42-a_); rng[1] = max(rng[1], -5.42+a_); rng[2] = max(rng[2], np.abs(q).max()*fac)
    print("disc: |f_u+5.42| <= %.2f, |f_v| <= %.2f" % (max(rng[1]+5.42, -5.42-rng[0]), rng[2]))
def toep(ph, qh, l0):                                     # matrix out x in of p+qK at one node, ph,qh modes -l0..l0
    idx = np.clip(mo[:, None]-m[None]+l0, -1, 2*l0+1); P = np.r_[ph, 0, 0]; Q = np.r_[qh, 0, 0]; bad = (idx < 0) | (idx > 2*l0); idx = np.where(bad, 2*l0+1, idx); return P[idx]+Q[idx]*km
# ---------- rows and weights
Wc = np.array([1.]+[W(nodes[j]+etas[j]) if nodes[j] < R1-1e-9 else W(nodes[j+1]) for j in range(nc)]); tau2 = 300.
lowm = np.abs(m) <= mlo; qrow = np.where(lowm[None, :] & (np.arange(nt)[:, None] <= nlo), qlo, qhi)**2
pc = ser["pc"]; N0 = (len(pc)-1)//2
def leftnull():                                           # left null vector of the Bloch operator at 0 on |m|<=M
    q0 = Qk[0]; n = 60; u = th(q0[None], mq)[0]; v = th((q0*kmq)[None], mq)[0]; _, p, q = fall(u, v); ph, qh = np.fft.fft(p)/NTH, np.fft.fft(q)/NTH; mm = np.arange(-n, n+1); i = mm[:, None]-mm[None]
    Bm = ph[i]+qh[i]/(1-1j*om*mm)+np.diag(-aj[0]**2*mm**2+1j*om*mm); w_, V = np.linalg.eig(Bm.conj().T); e = V[:, np.argmin(np.abs(w_))]; return e[n-M:n+M+1]
evec = leftnull(); evec = evec/np.linalg.norm(evec)
def critical():                                           # constant force c on the last cell which excites no decaying exponent mu of the problem at r=infinity: x* B(mu)=0, Re mu<0 implies x* int exp(-(mu+i k m) s) ds c=0; |c|=1, phases relative to the middle of the cell
    k_ = aj[0]; g_ = lambda c: th(c[None], mq)[0]; _, p, q = fall(g_(Qk[0]), g_(Qk[0]*kmq)); i = (m[:, None]-m[None]) % NTH; B0 = (np.fft.fft(p)/NTH)[i]+(np.fft.fft(q)/NTH)[i]*km+np.diag(-(k_*m)**2+1j*om*m)
    la, X = np.linalg.eig(np.block([[np.zeros((L_, L_)), np.eye(L_)], [-B0.conj().T, np.diag(2j*k_*m)]])); mu = la.conj(); dec = (mu.real < 0) & (np.arange(2*L_) != np.argmin(np.abs(mu))); assert dec.sum() == L_-1
    nu = mu[dec][:, None]+1j*k_*m[None]; A = X[:L_, dec].conj().T*np.sinh(nu*etas[-1])/nu; return np.linalg.svd(A/np.linalg.norm(A, axis=1)[:, None])[2][-1].conj()
if ctl == "dir": cvec = critical(); evec = evec-cvec*np.vdot(cvec, evec); evec = evec/np.linalg.norm(evec)       # control: a row that does not see the critical force of the last cell (same number of rows)
# ---------- disc: Gauss nodes in s=r^2, exact for all polynomials that occur
np_, nsd = 13, 84; ss, ws = np.polynomial.legendre.leggauss(nsd); ss = (ss+1)/2; ws = ws/4
def disc():
    ud = sol["d"]; nj = sol["nj"]; z = np.zeros((nsd, len(sm)), complex)
    for i, mm in enumerate(sm):
        if nj[i]: z[:, i] = ud[i, :nj[i]]@zern(mm, nj[i], ss)[0]
    _, p, q = fall(th(z, sm), th(z*skm, sm)); note_disc(); ld = 88; ix = np.arange(-ld, ld+1) % NTH; ph, qh = (np.fft.fft(p, axis=1)/NTH)[:, ix], (np.fft.fft(q, axis=1)/NTH)[:, ix]
    Md = M+ld; od = np.arange(-Md, Md+1); D = L_*np_
    Rv = np.zeros((L_, np_, nsd)); Rl = Rv*0; E = np.zeros((2*L_, D+1), complex)
    for a, mm in enumerate(m):
        Rv[a], Rl[a], _ = zern(mm, np_, ss); v, _, d = zern(mm, np_, np.ones(1)); E[a, a*np_:(a+1)*np_] = v[:, 0]; E[L_+a, a*np_:(a+1)*np_] = d[:, 0]+v[:, 0]/2        # w=sqrt(r) z
    T = np.zeros((D+1, D+1), complex); H = np.zeros((L_*(np_-1), D+1), complex); g0 = np.zeros((nsd, len(sm)), complex)
    for i, mm in enumerate(sm):
        if nj[i] and np.abs(sol["g0"][i]).max() > 0: g0[:, i] = sol["g0"][i, :nj[i]]@zern(mm, nj[i], ss)[0]
    Gz = np.zeros((D+1, D+1), complex)
    def row(i):
        idx = od[:, None]-m[None]+ld; bad = (idx < 0) | (idx > 2*ld); idx = np.where(bad, 0, idx); A = np.where(bad, 0, ph[i][idx]+qh[i][idx]*km); A[ld+np.arange(L_), np.arange(L_)] += 1j*om*m
        G = np.zeros((len(od), D+1), complex); G[:, :D] = (A[:, :, None]*Rv[None, :, :, i]).reshape(len(od), D)
        for a in range(L_): G[ld+a, a*np_:(a+1)*np_] += Rl[a, :, i]
        gg = np.zeros(len(od), complex); l1 = min(Md, MU); gg[Md-l1:Md+l1+1] = g0[i, MU-l1:MU+l1+1]; G[:, D] = -gg; return G*np.sqrt(ws[i])
    for i in range(nsd):
        G = row(i)
        for a in range(L_): H[a*(np_-1):(a+1)*(np_-1)] += np.sqrt(ws[i])*Rv[a, :np_-1, i][:, None]*G[ld+a][None]
        Z = np.zeros((L_, D+1), complex)
        for a in range(L_): Z[a, a*np_:(a+1)*np_] = Rv[a, :, i]
        Gz += ws[i]*(Z.conj().T@Z)
    for i in range(nsd):
        G = row(i)
        for a in range(L_): G[ld+a] -= np.sqrt(ws[i])*Rv[a, :np_-1, i]@H[a*(np_-1):(a+1)*(np_-1)]
        T += G.conj().T@G
    q2 = np.array([[qlo**2 if (abs(mm) <= mlo and j <= nlo//2) else qhi**2 for j in range(np_-1)] for mm in m]).ravel(); return T, H, q2, Gz, E
def cell(j):
    r, u, v, ms = field(j); uu = th(u, ms); vv = th(v, ms); _, p, q = fall(uu, vv); mu_ = max(margin(u, ms, etas[j]), margin(v, ms, etas[j])); ur[0] = min(ur[0], uu.min()-mu_, vv.min()-mu_); ur[1] = max(ur[1], uu.max()+mu_, vv.max()+mu_); ph, qh = np.fft.fft(p, axis=1)/NTH, np.fft.fft(q, axis=1)/NTH
    lmax = min(2*ms[-1], NTH//2-1); al = np.arange(-lmax, lmax+1); ph, qh = ph[:, al % NTH], qh[:, al % NTH]; et = etas[j]; note(p, q, ph, qh, al, et); far = np.abs(al) > LP
    pv, pe = model(ph[:, ~far], al[~far], j); qv, qe = model(qh[:, ~far], al[~far], j); perr = pe+(np.abs((PF*wf)@ph[:, far])*sup[:, None]).sum(); qerr = qe+(np.abs((PF*wf)@qh[:, far])*sup[:, None]).sum()
    l1p = float((np.abs(al)*np.abs(ph).max(0)).sum()); l1q = float((np.abs(al)*np.abs(qh).max(0)).sum()); rm = nodes[j]+et; ir = LI@(1/(rm+et*xc)**2); ire = min(4*(rm-et*(q_+1/q_)/2)**-2*q_**-dp/(q_-1) for q_ in (4., 6., 8., 12.) if rm > et*(q_+1/q_)/2)+1e-15
    errs.append((perr, qerr, ire*(M*M+.25), l1p, l1q, 0.)); D = L_*(nb+4); sc = np.r_[1, et, np.ones(nb), 1, et]; t0_, t2 = T0*sc, T2*sc/et**2
    c0 = (.25-m**2)*ir[:, None]+1j*om*m; Gs = np.zeros((ng, no, nb+4, L_), complex)
    for i in range(ng):
        A = toep(pv[i], qv[i], LP); A[LP+np.arange(L_), np.arange(L_)] += c0[i]; Gs[i] = A[:, None, :]*t0_[i][None, :, None]
        for c in range(L_): Gs[i, LP+c, :, c] += t2[i]
    Gs = (Gs*np.sqrt(w*et)[:, None, None, None]).reshape(ng, no, D); H = np.einsum("ni,iax->nax", TS*np.sqrt(w), Gs[:, LP:LP+L_])            # P_n orthonormal on the cell: sqrt(w) TS
    Gs[:, LP:LP+L_] -= np.einsum("ni,nax->iax", TS*np.sqrt(w), H); T = np.zeros((D, D), complex)
    for i in range(ng): T += Gs[i].conj().T@Gs[i]
    g1 = (t0_*(w*et)[:, None]).T@t0_; Gz = np.kron(g1, np.eye(L_)); return T, H.reshape(nt*L_, D), Gz
def cholesky_ok(A, scale_err, dg):                            # A Hermitian (floats) up to an error of 2-norm <= scale_err in the scaled variables: proves A>=0
    d = 2.**-np.round(np.log2(np.sqrt(np.abs(dg))+1e-300)); B = A*d[:, None]*d[None]; n = len(B); e = 8*(n+3)*U*np.trace(B).real*1.1+scale_err(d); B[np.arange(n), np.arange(n)] -= e
    try: np.linalg.cholesky(B); return True, e
    except np.linalg.LinAlgError: return False, e
names = ("q", "z", "s", "D"); S = [None]*4; okall = True; worst = [0.]*4; shift = 3e-8
TT, HH, q2, Gz, E = disc(); D = L_*np_; print("disc %.0f s %.0f MB" % (time.time()-t0, mem()), flush=True)
# variables (d_rest, s, y0) instead of the disc coefficients: the coefficients j=0,1 are expressed by y0
rest = np.array([a*np_+j for a in range(L_) for j in range(2, np_)]+[D]); piv = np.array([a*np_+j for a in range(L_) for j in range(2)]); E2 = E[:, piv]; iE = np.linalg.inv(E2); X = np.zeros((D+1, len(rest)+2*L_), complex)
X[rest, np.arange(len(rest))] = 1; X[piv, :len(rest)] = -iE@E[:, rest]; X[piv, len(rest):] = iE; TT = X.conj().T@TT@X; HH = HH@X; Gz = X.conj().T@Gz@X; es = np.zeros(X.shape[1]); es[len(rest)-1] = 1
def forms(T, H, q2, Gz, wt, w1, outer, sdiag, k=0):    # k: number of the outer cell; the weights of the rows H_2 grow from cell to cell (any positive weights serve, H_2 x=0)
               # the four forms on one cell; outer: r>R1
    HH = lambda c: (H.conj().T*c)@H; o_ = np.ones(len(H))
    if outer: g_ = min(4.**(k+1), tau2/qlo**2); G2_ = [min(c**2*4.**(k+1), 200*tau2) for c in (C0, CS, CD)]; P = [HH(q2)*g_-T, HH(o_)*G2_[0]-Gz, HH(o_)*G2_[1], HH(o_)*G2_[2]-Gz/w1]
    else: P = [HH(q2)-T, C0**2*HH(np.ones(len(H)))-Gz, CS**2*HH(np.ones(len(H))), CD**2*HH(np.ones(len(H)))-Gz/w1]
    if sdiag is not None: P[2] = P[2]-np.diag(sdiag)
    return [.5*(p+p.conj().T)*wt**2 for p in P]
nl = len(rest); jS = int(np.flatnonzero(nodes >= R1-1e-9)[0]); jstart = -1
if ctl == "resume": S = list(np.load(sys.argv[3]+".S.npy")); jstart = jS                 # development only: result line says PARTIAL
for j in range(jstart, nc):
    if j == jS and ctl == "": np.save(sys.argv[3]+".S.npy", np.array(S))
    if j >= 0:
        T, H, Gz = cell(j); outer = nodes[j] >= R1-1e-9; q2 = qrow.ravel()
        if j == nc-1:                                     # last cell: zero data at R2, constant row only in the direction evec
            D_ = L_*(nb+2); H0 = H[:L_]; evec = evec*np.exp(1j*m*(phi[j]+phi[j+1])/2); keep = (np.conj(evec)[None]@H0); T = T+H0.conj().T@H0-keep.conj().T@keep; H = np.r_[keep, H[L_:]]; q2 = np.r_[q2[M], q2[L_:]]
            if ctl == "noe": T = T+keep.conj().T@keep; H = H[1:]; q2 = q2[1:]                  # control: without the row of the phase flux there are more unknowns than equations
            T, H, Gz = T[:D_, :D_], H[:, :D_], Gz[:D_, :D_]
        kc = int(round((nodes[j]-R1)/.5)); F4 = forms(T, H, q2, Gz, Wc[j+1], Wc[j+1], outer, None, kc); nl = 2*L_; ne = L_*(nb+2); hd = (np.abs(H)**2).sum(0); td = np.abs(T.diagonal()); zd = np.abs(Gz.diagonal())
    else: F4 = forms(TT, HH, q2, Gz, 1., 1., False, es); ne = len(rest); outer = False; hd = (np.abs(HH)**2).sum(0); td = np.abs(TT.diagonal()); zd = np.abs(Gz.diagonal())+es
    for f in range(4):
        F = F4[f]; n = len(F)
        if j >= 0: F[:nl, :nl] += S[f]
        c = [min(4.**(kc+1), tau2/qlo**2)*qhi**2]+[min(z**2*4.**(kc+1), 200*tau2) for z in (C0, CS, CD)] if outer else [qhi**2, C0**2, CS**2, CD**2]; wt = Wc[j+1]**2
        def er(d, c=c[f], f=f):                           # forming errors: Gram matrices (inner products in blocks of < 200 terms, 25 blocks) 2e-13, entries of G relative 1e-13 in the column norm
            d = d*d; e1 = 2e-13*c*(hd@d); return wt*(e1+(2e-13*(td@d)+2e-13*np.sqrt((td@d)*((hd+td)@d)) if f == 0 else 2e-13*(zd@d)))
        dg = np.diag(F).real.copy()
        if ne < n:
            dl = 1/np.sqrt(np.abs(np.diag(F)[:ne].real)+1e-300); Fl = F[:ne, :ne]*dl[:, None]*dl[None]
            try: C = np.linalg.cholesky(Fl)
            except np.linalg.LinAlgError: print("FAIL form %s cell %d r=%.1f (not positive), least scaled eigenvalue %.2e" % (names[f], j, nodes[max(j, 0)], np.linalg.eigvalsh(Fl)[0])); okall = False; break
            Y = np.linalg.solve(C, F[:ne, ne:]*dl[:, None]); Sn = F[ne:, ne:]-Y.conj().T@Y; Sn = .5*(Sn+Sn.conj().T); dd = np.abs(np.diag(F)[ne:].real); Sn -= np.diag(shift*dd+1e-300); F = F.copy(); F[ne:, ne:] -= Sn; S[f] = Sn; F = .5*(F+F.conj().T)
        ok, e = cholesky_ok(F, er, dg); worst[f] = max(worst[f], e)
        if not ok: d_ = 1/np.sqrt(np.abs(dg)); print("FAIL form %s cell %d r=%.1f: Cholesky with shift %.1e, least scaled eigenvalue %.2e" % (names[f], j, nodes[max(j, 0)], e, np.linalg.eigvalsh(F*d_[:, None]*d_[None])[0])); okall = False; break
    if not okall: break
    if j % 40 == 0: print("cell %d r=%.1f  %.0f s %.0f MB  shifts" % (j, nodes[j], time.time()-t0, mem()), ["%.0e" % z for z in worst], flush=True)
er = np.array(errs) if errs else np.zeros((1, 6)); 
print("u, v in [%.4f, %.4f] for r<=R2" % tuple(ur)); print("potential cut: sup errors f_u %.2e f_v %.2e, 1/r^2 term %.2e; sum|l p_l| %.0f, sum|l q_l| %.0f; range f_u [%.4f, %.4f], |f_v| <= %.4f (largest margin %.3f)" % (er[:, 0].max(), er[:, 1].max(), er[:, 2].max(), er[:, 3].max(), er[:, 4].max(), rng[0], rng[1], rng[2], rng[3]))
np.savez(sys.argv[3], ok=okall, par=np.array([M, LP, R1, R2, qlo, qhi, mlo, nlo, C0, CS, CD]), err=er.max(0), rng=rng[:3], ur=ur, evec=evec, worst=worst)
print("RESULT core%s: M=%d R1=%g R2=%g q=%g/%g (|m|<=%d, n<=%d) C0=%g Cs=%g CD=%g cells %d (%.0f s, %.0f MB): %s" % (" control "+ctl if ctl else "", M, R1, R2, qlo, qhi, mlo, nlo, C0, CS, CD, nc, time.time()-t0, mem(), ("PARTIAL " if ctl == "resume" else "")+("PASS" if okall else "FAIL")))
