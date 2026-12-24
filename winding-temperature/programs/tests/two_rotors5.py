# Set two (floating point): ring of 5 rotors, total charge 0 (4 relative angles), exact diagonalisation in the charge basis.
# Entropy inequalities (5.1) for k = 0, 1, 2 and m = +-1, +-2 and both bounds for the current at 31 times, and Lemmas 3.1, 3.2 and 4.6 with real winding sectors.
# The cut-off functions chi_k depend on the largest link angle. Three controls must fail. About 260 MB.
import numpy as np, itertools, resource, sys
pi = np.pi; NR = 5; R2 = 14; M = 20
v = [n for n in itertools.product(range(-4, 5), repeat=4)]; v = np.array(v); v = np.hstack([v, -v.sum(1, keepdims=True)])
v = v[(v**2).sum(1) <= R2]; dim = len(v); print('dim', dim)
g = 2*pi*(np.arange(M)+.5*0+0.31)/M      # shifted grid; phases corrected below
A = np.meshgrid(g, g, g, g, indexing='ij'); th = [a.ravel() for a in A]+[np.zeros(M**4)]
lk = np.array([np.angle(np.exp(1j*(th[(j+1) % NR]-th[j]))) for j in range(NR)])
w = np.rint(lk.sum(0)/2/pi).astype(int); far = pi-abs(lk).max(0)     # distance to a slip
diff = (v[:, None, :4]-v[None, :, :4])
def op(f):               # matrix of multiplication by f(theta) in the charge basis
    F = np.fft.fftn(f.reshape(M, M, M, M))/M**4
    q = np.arange(M); ph = np.exp(-1j*0.31*2*pi/M*np.where(q < M/2, q, q-M))
    F = F*ph[:, None, None, None]*ph[None, :, None, None]*ph[None, None, :, None]*ph[None, None, None, :]
    d = diff % M; return F[d[..., 0], d[..., 1], d[..., 2], d[..., 3]]
bad = 0; ct = [-9, -9, -9]
def chk(name, small, big):
    global bad
    ok = small <= big+1e-9*max(1, abs(big)); bad += (not ok); return '%s %s %.4g <= %.4g' % ('' if ok else 'FAIL', name, small, big)
cosb = np.zeros((dim, dim)); sinb = np.zeros((dim, dim), complex)
for j in range(NR):
    e = np.zeros(NR, int); e[(j+1) % NR] = 1; e[j] = -1
    B = ((v[:, None, :]-v[None, :, :]) == e).all(-1).astype(float)      # e^{i(th_{j+1}-th_j)}
    cosb = cosb+(B+B.T)/2; sinb = sinb+(B-B.T)/2j
d0, d1, d2 = .15, .55, .8; et = d1-d0
p = np.clip((far-d0)/et, 0, 1); gg = np.clip((d2-far)/(d2-d1), 0, 1); ell = np.sqrt(2)/min(et, d2-d1)
ks = [-2, -1, 0, 1, 2]; chi2 = {k: op((w == k)*p**2) for k in ks}; chi = {k: op((w == k)*p) for k in ks}
gr2 = {k: op((w == k)*((far > d0) & (far < d1))*2/et**2) for k in ks}; Zop = op((far <= d2)*1.); g2 = op(gg**2)
Xs = {k: op((w == k)*(far >= d0)) for k in ks}
for U, J, T in ((1., 1., .5), (1.5, 1., .6), (2., 1., 1.), (3., 2., 1.)):
    H = np.diag(U/2*(v**2).sum(1))-J*cosb; E, W = np.linalg.eigh(H); pr = np.exp(-(E-E[0])/T); Z = pr.sum(); pr /= Z; Fr = -T*np.log(Z)+E[0]
    rho = (W*pr)@W.T; rh = (W*np.sqrt(pr))@W.T; tr = lambda a, b: np.einsum('ij,ji->', a, b).real
    PZ = tr(rho, Zop); out = []
    pk = {k: tr(rho, chi2[k]) for k in ks}
    # inside Lemma 3.1: energy in the set Z
    Hp = H+NR*J*np.eye(dim); Lam = NR*np.log(1+np.sqrt(4*pi*T/U))+NR*J/T
    P = tr(rho, g2); tau = tr(rh@g2@rh, Hp); out.append(chk('Tr tau H\'', tau, 2*T*P*(1+np.log(1/P)+Lam)))
    ng = sum(tr(rho*v[:, i][:, None]*v[:, i][None, :], g2) for i in range(NR)); out.append(chk('sum n g^2 n', ng, 2/U*(2*tau+2*U*ell**2*PZ)))
    rate = ell*np.sqrt(8*T*U*(1+np.log(1/PZ)+Lam)+4*U**2*ell**2)
    # Lemma 3.2
    X = chi[1]@rh-rh@chi[1]; out.append(chk('Lemma 3.2', (abs(X)**2).sum(), U/4/T*tr(rho, gr2[1])))
    # Lemma 4.6
    for k in (1, 2):
        Om = op((w == 0)*(pi-far+2*pi*k/NR <= pi-d1)); Tk = NR*J*(1-np.cos(2*pi*k/NR)); out.append(chk('Lemma 4.6 k=%d' % k, tr(rho, Om)*np.exp(-Tk/T), pk[k])); ct[2] = max(ct[2], np.log(tr(rho, Om)/pk[1])) if k == 1 else ct[2]
    rY = {}
    for k in (0, 1, 2):
        for m in (-2, -1, 1, 2):      # rho(g_m X_k) exactly: shift = phases on charge states
            ph = np.exp(1j*2*pi*m/NR*(v*np.arange(NR)).sum(1)); rY[k, m] = tr(rho*ph[:, None]*ph.conj()[None, :], Xs[k])   # f(th - phi) = V* f V, V = diag(ph); must be below rho(w=k+m) + (links that cross pi)
    ts = np.concatenate([[0], np.geomspace(.05, 400, 30)]); I = (J/NR)*sinb
    for k in (0, 1, 2):
        sg = rh@chi2[k]@rh/pk[k]; ev = np.clip(np.linalg.eigvalsh(sg), 1e-16, None); mS = (ev*np.log(ev)).sum()
        S0 = mS+(tr(sg, H)-Fr)/T; out.append(chk('S(sigma_%d|rho)' % k, S0, np.log(1/pk[k]))); ct[0] = max(ct[0], S0/np.log(1/pk[k])-.4)
        sE = W.T@sg@W; rat = 0; cur = []; low = []; m41 = []; win = []
        for t in ts:
            f = np.exp(-1j*E*t); st = W@(sE*f[:, None]*f.conj()[None, :])@W.T
            It = tr(st, I); cur.append(It); win.append(tr(st, Xs[k])); C = tr(st, cosb)
            rat = max(rat, abs(tr(1j*(H@chi[k]-chi[k]@H), st)))
            for m in (-2, -1, 1, 2):
                sm = 2*pi*m/NR; Sm = S0+J*((1-np.cos(sm))*C+np.sin(sm)*NR*It/J)/T     # exact entropy of the shifted state
                Tm = NR*J*(1-np.cos(sm)); m41.append(np.log(1/pk[k])+(Tm+NR*np.sin(sm)*It)/T-Sm); ct[1] = max(ct[1], Tm/T-m41[-1])
                # (5.2) with Y = g_m{w=k, far>=d0}: probability in the shifted state = win, rho(Y) computed exactly on the grid
                low.append(Sm-(win[-1]*np.log(1/rY[k, m])-np.log(2)))
        out.append(chk('rate k=%d' % k, rat, PZ/pk[k]*rate)); out.append(chk('(5.1) k=%d' % k, -min(m41), 0)); out.append(chk('(5.2) k=%d' % k, -min(low), 0))
        s1 = np.sin(2*pi/NR)
        if k == 0: out.append(chk('I in sigma_0', max(map(abs, cur)), 0))
        if k == 1:
            up = (NR*J*(1-np.cos(2*pi/NR))+T*np.log(1/pk[1]))/(NR*s1); lo = [(q*T*np.log(1/rY[1, 1])-T*np.log(2)-NR*J*(1-np.cos(2*pi/NR))-T*np.log(1/pk[1]))/(NR*s1) for q in win]
            out.append(chk('current <= upper', max(cur), up)); out.append(chk('lower - current', max(l-c for l, c in zip(lo, cur)), 0))
            out.append('I(0) %.3f classical %.3f I(t) in [%.3f, %.3f]; win(0) %.3f win(end) %.3f; best lower bound %.3f' % (cur[0], J*s1, min(cur), max(cur), win[0], win[-1], max(lo)))
            out.append('rho(g_1 X_1) %.3e rho(w=2) %.3e' % (rY[1, 1], tr(rho, op((w == 2)*1.))))
    print('U %.1f J %.1f T %.2f  P_Z %.3f p_k %s' % (U, J, T, PZ, {k: float('%.3g' % pk[k]) for k in (0, 1, 2)})); [print('   ', o) for o in out]
print('control refused' if ct[0] > 0 else 'FAIL control accepted', 'entropy at most 0.4 ln(1/p): largest S/ln(1/p) %.3f' % (ct[0]+.4))
print('control refused' if ct[1] > 0 else 'FAIL control accepted', '(5.1) without the energy of the twist: violated by %.3f' % ct[1])
print('control refused' if ct[2] > 0 else 'FAIL control accepted', 'weight of the sector without the price of the twist: ln(P(Omega)/p_1) = %.3f' % ct[2]); bad += min(ct) <= 0
print('RESULT', 'PASS' if not bad else 'FAIL %d' % bad, 'MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
