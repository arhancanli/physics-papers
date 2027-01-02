"""Rings of L quantum rotors, H = sum_x U_x (n_x-nu_x)^2/2 + sum_b J_b (1-cos phi_b): the inequalities of the paper on exact small cases (floating point).
Modes: glue | lemma [a b] (only the cases a to b-1 of 0 to 7: less memory) | time.  Bond variables: theta_x = theta_1 + sum_{b<x} phi_b, n_x = m_{x-1} - m_x with integers m_b (m_0 = total charge, m_L = 0)."""
import sys, time, resource, gc
import numpy as np
from scipy import fft as sf
from scipy.optimize import brentq
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.special import jv
BAD = []
def check(name, ok):
    if not ok: BAD.append(name)
    return 'ok' if ok else 'FAIL(' + name + ')'
def g(y):
    y = np.clip(y, 0, None); return np.where(y < 1, 1/np.maximum(1-y, 1e-12)**2 - 1 - 2*y, np.inf)
def phases(J, k):                       # J_b sin q_b = I, sum q_b = 2 pi k; None if no such I below the weakest junction
    J = np.array(J, float); f = lambda I: np.arcsin(np.minimum(1, I/J)).sum() - 2*np.pi*k
    if k == 0: return 0*J
    return np.arcsin(brentq(f, 0, J.min())/J) if f(J.min()) > 0 else None
def constants(J, U, d, mbar):           # K, sigma^2, X, hypothesis (H)
    J, U = np.array(J), max(U); u = 4*U; s2 = 2/np.pi*np.sqrt(U/(J.min()*np.sin(2*d)))
    return max(J.max()*d**3/6, 4*u/d**2), s2, (np.pi/2-2*d-mbar)**2/(4*s2), np.pi/2-4*d-mbar >= np.sqrt(3*s2)

class Torus:                            # the true Hamiltonian on all angles, total charge N, any offset charges
    def __init__(s, m, J, U, nu, N):
        s.L = L = len(J); s.J, s.U, s.nu, s.N, D = np.array(J, float), np.array(U, float), np.array(nu, float), N, L-1
        a = (np.arange(m)-m//2)*2*np.pi/m; ax = np.meshgrid(*[a]*D, indexing='ij', sparse=True); last = -sum(ax)
        s.wind = -np.round(last/(2*np.pi)); s.phi = [np.broadcast_to(x, (m,)*D) for x in ax] + [last+2*np.pi*s.wind]
        s.V = sum(j*(1-np.cos(p)) for j, p in zip(J, s.phi))
        f = sf.fftfreq(m, 1/m); mm = [N] + list(np.meshgrid(*[f]*D, indexing='ij', sparse=True)) + [0]
        s.T = sum(s.U[x]/2*(mm[x]-mm[x+1]-nu[x])**2 for x in range(L))
    def H(s, f): return sf.ifftn(s.T*sf.fftn(f)) + s.V*f
    def phase(s, q):                    # sum_x w_x v_x of Section 3, w = nu + c U_x^{-1}/sum U^{-1}
        c = s.N-s.nu.sum(); s.w = s.nu + c/s.U/(1/s.U).sum(); s.const = c*c/2/(1/s.U).sum()
        return sum(s.w[b:].sum()*(s.phi[b-1]-q[b-1]) for b in range(1, s.L))
    def state(s, k, q, d, K, walls=True, cap=3e3):
        y = [(np.abs(p)-np.pi/2+2*d)/d for p in s.phi]; ok = (np.abs(s.wind-k) < .5) & np.all([v < 1-1e-9 for v in y], axis=0)
        W = sum(K*g(np.where(ok, v, 0)) for v in y) if walls else 0*s.V
        ok &= W < cap; idx = np.flatnonzero(ok)
        if len(idx) == 0: return None
        pot = (s.V+W).ravel()[idx]; buf = np.zeros(s.V.shape, complex); ph = s.phase(q)
        def mv(x): buf[...] = 0; buf.ravel()[idx] = x.ravel(); return sf.ifftn(s.T*sf.fftn(buf)).ravel()[idx] + pot*x.ravel()
        E, v = eigsh(LinearOperator((len(idx),)*2, matvec=mv, dtype=complex), k=1, which='SA', tol=1e-10, maxiter=8000, v0=np.exp(1j*ph.ravel()[idx]-pot))
        psi = np.zeros(s.V.shape, complex); psi.ravel()[idx] = v[:, 0]; F = psi*np.exp(-1j*ph); F *= np.exp(-1j*np.angle(F.sum()))
        return E[0], psi, F, np.where(ok, W, 0), ok

def glue():
    """Section 3 and 6: the offset charges drop out up to a constant, and (H-E')Psi = -W Psi has no surface term."""
    rng = np.random.default_rng(7)
    for m, J, U in ((81, [1]*3, [.02]*3), (161, [1]*3, [.02]*3), (321, [1]*3, [.02]*3), (121, [1, 1.2, 1.1], [.02, .012, .016]), (45, [1]*4, [.02]*4)):
        L, d = len(J), .2; K = constants(J, U, d, 0)[0]; nu = rng.uniform(-3, 3, L); N = int(rng.integers(-3, 4)); q = phases(J, 0)
        a = Torus(m, J, U, 0*nu, 0).state(0, q, d, K); T = Torus(m, J, U, nu, N); E, psi, F, W, ok = T.state(0, q, d, K)
        r, w = np.linalg.norm(T.H(psi)-E*psi), np.linalg.norm(W*F); p = T.state(0, q, d, K, walls=False); r0 = np.linalg.norm(T.H(p[1])-p[0]*p[1])
        print(f'L={L} m={m}: E(nu)-const-E(0) = {E-T.const-a[0]:+.1e} {check("glue", abs(E-T.const-a[0]) < 1e-5)}; control, constant left out {E-a[0]:+.1e};',
              f'|F-F(nu=0)| = {np.linalg.norm(F-np.abs(a[2])):.1e}; |(H-E)Psi| = {r:.4f}, |W F| = {w:.4f} {check("surface", abs(r-w) < .05*w)}; plain walls |(H-E)Psi| = {r0:.4f}')

def lemma_case(J, U, k, d, n, A, eta):
    L = len(J); D = L-1; q = phases(J, k); mbar = q.max()+eta; K, s2, X, H = constants(J, U, d, mbar)
    x = (np.arange(n)-(n-1)/2)*2*A/n; ax = np.meshgrid(*[x]*D, indexing='ij', sparse=True); dev = list(ax)+[-sum(ax)]
    kk = [sf.fftfreq(n, 1/n)*np.pi/A]*(D-1)+[sf.rfftfreq(n, 1/n)*np.pi/A]; km = [0]+list(np.meshgrid(*kk, indexing='ij', sparse=True))+[0]
    T = sum(U[i]/2*(km[i]-km[i+1])**2 for i in range(L)); V = sum(J[b]*(1-np.cos(q[b]+dev[b])) for b in range(L))
    def ground(s, start=None):
        W, ok = 0, True
        for b in range(L):
            y = (np.abs(q[b]+dev[b])-np.pi/2+2*d-s[b])/d; ok = ok & (y < 1-1e-9); W = W+K*g(np.where(y < 1, y, 0))
        idx = np.flatnonzero(ok & (W < 50*K+3)); pot = (V+W).ravel()[idx]; buf = np.zeros((n,)*D); del W, ok
        def mv(z): buf[...] = 0; buf.ravel()[idx] = z.ravel(); return sf.irfftn(T*sf.rfftn(buf), s=buf.shape).ravel()[idx] + pot*z.ravel()
        v0 = np.exp(-(pot-pot.min())/np.sqrt(max(U))/2) if start is None else start.ravel()[idx]
        e, v = eigsh(LinearOperator((len(idx),)*2, matvec=mv, dtype=float), k=1, which='SA', v0=v0, tol=1e-9, ncv=12 if n**D < 3e5 else 7, maxiter=6000); gc.collect()
        buf[...] = 0; buf.ravel()[idx] = v[:, 0]; return e[0], buf
    e, F = ground(np.zeros(L)); P = F*F; b = int(np.argmax(q)); o = np.zeros(L); o[b] = d
    out, inn = ground(o, F)[0], ground(-o, F)[0]; eb, em = (e-out)/K, (inn-e)/K
    phi = np.broadcast_to(q[b]+dev[b], P.shape); m = (phi*P).sum(); var = ((phi-m)**2*P).sum(); y = (np.abs(phi)-np.pi/2+2*d)/d
    G2 = np.where(P > 0, g(np.where(y < 1, y, 0)), 0)**2; p = P[y > 0].sum(); Y = (G2*P).sum()
    cur = [J[c]*(np.sin(q[c]+dev[c])*P).sum() for c in range(L)]; I = J[0]*np.sin(q[0])
    print(f'L={L} J={J if max(J)>min(J) else 1} U={max(U)} q_max={np.degrees(q.max()):.1f} deg d={d} n={n}: (H) {check("H", H)}; mean-q_b {m-q[b]:+.1e} {check("mean", abs(m-q[b]) <= max(eta, 1e-6))};',
          f'var {var:.5f} <= {s2:.5f} {check("var", var <= s2)}; e_b/K {eb:.1e} <= {em:.1e} <= 0.324 {check("wall", -1e-9 < eb <= em+1e-9 and em <= .324)}; P {p:.1e} <= {2*np.exp(-2*X):.1e} {check("P", p <= 2*np.exp(-2*X))};',
          f'<g^2> <= 4.41 P {check("g2", Y <= 4.41*p)}; |W_b F| {K*np.sqrt(Y):.1e} <= {3*K*np.exp(-X):.1e} {check("norm", Y <= 9*np.exp(-2*X))}; currents/I {min(cur)/I if I else 0:.4f} to {max(cur)/I if I else 0:.4f}')
    if eta:
        rho = max(J)*s2/2+35*K/d*np.exp(-2*X); print(f'   unequal junctions: condition (R) 2 rho = {2*rho:.1e} < eta J_min cos(m) = {eta*min(J)*np.cos(mbar):.1e}: {2*rho < eta*min(J)*np.cos(mbar)}; |mean-q_b| <= 2 rho/(J_min cos m): {check("mean2", abs(m-q[b]) <= 2*rho/min(J)/np.cos(mbar))}; current between I-2 rho and I+2 rho: {check("flow", max(abs(c-I) for c in cur) <= 2*rho)}')
    if k == 1 and max(J) == min(J): print('   control: with the curvature J in the place of J sin(2 delta) the variance bound must fail:', check('control', var > 2/np.pi*np.sqrt(max(U))))

def lemma():
    """Section 4 and 5 on a grid in the deviations phi_b-q_b: mean, variance, moved wall, <g^2>, norm of the wall term."""
    jobs = [([1]*3, [.02]*3, 0, .2, 150, 1.25, 0), ([1]*4, [.02]*4, 0, .2, 44, 1.25, 0), ([1]*5, [.02]*5, 0, .2, 24, 1.3, 0), ([1]*6, [.02]*6, 0, .2, 13, 1.3, 0),
            ([1]*5, [4e-6]*5, 1, .05, 24, .28, 0), ([1, 1.03, 1.01, 1.02, 1.03], [1e-6, .8e-6, .7e-6, 1e-6, .9e-6], 1, .04, 24, .2, .01), ([1, 1.03, 1.01, 1.02, 1.03], [1e-7, .8e-7, .7e-7, 1e-7, .9e-7], 1, .035, 24, .13, .02), ([1, 1.3, 1.1, 1.2], [.02, .01, .015, .02], 0, .2, 44, 1.25, 0)]
    for job in jobs[slice(*map(int, sys.argv[2:4]))] if len(sys.argv) > 3 else jobs: lemma_case(*job); gc.collect()

def chebyshev(H, psi, t, top):
    a = b = top/2; a *= 1.01; z = a*t; f0 = psi; f1 = (H(psi)-b*psi)/a; out = jv(0, z)*f0-2j*jv(1, z)*f1
    for n in range(2, int(z+20+8*z**(1/3))): f0, f1 = f1, 2*(H(f1)-b*f1)/a-f0; out = out+2*(-1j)**n*jv(n, z)*f1
    return out*np.exp(-1j*b*t)
def evolve(only=None):
    """The true dynamics. First the state of the theorem (L = 3, q = 0), then Gaussian starts around a twist (NOT the state of the theorem)."""
    L, U, d, m = 3, .02, .2, 41; nu = [.3, -.4, .2]; K = constants([1]*L, [U]*L, d, 0)[0]; T = Torus(m, [1]*L, [U]*L, nu, 0); E, psi, F, W, ok = T.state(0, np.zeros(L), d, K)
    f, line, w = psi, [], np.linalg.norm(W*F)
    for t in (20, 40, 60): f = chebyshev(T.H, f, 20, T.T.max()+T.V.max()); D = np.linalg.norm(f-np.exp(-1j*E*t)*psi); line.append(f'{D:.3f} <= {w*t:.3f} {check("time", D <= w*t)}')
    print(f'L=3 q=0 U/J={U}: |Psi_t - e^(-iEt)Psi| <= t |W F| at t = 20, 40, 60: ' + ', '.join(line))
    for L, U, keep in ((5, .002, True), (5, .5, False), (4, .002, False), (3, .002, False)):
        m, q = 21, 2*np.pi/L; T = Torus(m, [1]*L, [U]*L, np.linspace(-.3, .4, L), 0); ph = T.phase(np.full(L, q)); ep = 2-2*np.cos(2*np.pi*np.arange(1, L)/L)
        G = lambda r: .5*np.sqrt(max(np.cos(q), .3)/U)*(np.cos(2*np.pi*np.arange(1, L)*r/L)/np.sqrt(ep)).sum()/L
        Q = sum(G(a-b)*(T.phi[a]-q)*(T.phi[b]-q) for a in range(L) for b in range(L)); f = np.where(np.abs(T.wind-1) < .5, np.exp(-Q), 0)*np.exp(1j*ph); f /= np.linalg.norm(f)
        cur = [(abs(f)**2*np.sin(T.phi[0])).sum()]; dt = (10 if U < .1 else 3)/np.sqrt(U)
        for _ in range(3): f = chebyshev(T.H, f, dt, T.T.max()+T.V.max()); cur.append((abs(f)**2*np.sin(T.phi[0])).sum())
        good = cur[-1] > .9*np.sin(q) if keep else min(cur[1:]) < .6*np.sin(q)
        print(f'L={L} twist {np.degrees(q):.0f} deg, U/J={U}: mean of sin phi at t (JU)^(1/2) = 0, {dt*U**.5:.0f}, {2*dt*U**.5:.0f}, {3*dt*U**.5:.0f}: ' + ' '.join(f'{c:+.3f}' for c in cur), ('kept ' if keep else 'control, must be lost ')+check('current', good))
mode = sys.argv[1]; {'glue': glue, 'lemma': lemma, 'time': evolve}[mode]()
print(f'{" ".join(sys.argv[1:])}: ' + ('ALL OK' if not BAD else 'FAILED '+str(BAD)) + f'; peak memory {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f} MB, {time.process_time():.0f} s')
