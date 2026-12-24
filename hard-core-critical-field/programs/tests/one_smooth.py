# Test set one: the calculus of Section 10 (two dimensions, weights that vary slowly) on tori L1 x 64. Field A_2(a) and weight W(a) depend on the coordinate a only, so the second momentum is a good quantum number.
# The error R of (10.10) must fall when L1 doubles; the noise of the high modes must stay below (3/4) n^2 also at sigma = 0.9. Control: a rough weight. Floating point.
import numpy as np, resource, sys
step = lambda t: np.where(t <= 0, 0, np.where(t >= 1, 1, 1/(1+np.exp(np.clip(1/np.clip(t, 1e-9, 1)-1/np.clip(1-t, 1e-9, 1), -700, 700))))); L2 = 64; tau = 1e-3; rng = np.random.default_rng(4)
class Fn:                                             # chi_1, chi_2, Psi, vartheta of Section 10
    def __init__(s, m):
        ang = lambda t: np.pi/2*step((np.abs(t)-(4-2*m))/m); s.c1 = lambda t: np.sin(ang(t)); s.c2 = lambda t: np.cos(ang(t)); s.p = lambda t: (2+t)/6
        def Psi(t): t = np.asarray(t, float); a = np.maximum(4-t, 1e-300); b = np.maximum(4+t, 1e-300); c = s.c2(t)**4; return np.where(c > 0, .5*c*((2+t)**2/(36*a)+(2-t)**2/(36*b)), 0)
        x = np.cos(np.pi*(np.arange(1000)+.5)/2000); H = 4*np.outer(x, x); s.n = np.sqrt(Psi(H)+tau).mean(); s.G = lambda t: np.sqrt(Psi(t)+tau)/s.n
def go(m, L1, rough=False):
    F = Fn(m); a = np.arange(L1); x = 2*np.pi*a/L1; A2 = (2*np.pi/L1)*(.8+3*np.sin(x)); W0 = rng.uniform(.05, 3, L1) if rough else 1.5+np.cos(x); w0 = np.sqrt(W0); zeta = 1e-2/L1/L2; H = []; lo = 9
    for k in 2*np.pi*np.arange(L2)/L2:
        h = np.diag(2*np.cos(k+A2)); h[a, (a+1) % L1] += 1; h[(a+1) % L1, a] += 1; H.append(h); lo = min(lo, np.linalg.eigvalsh((1/w0)[:, None]*(4*np.eye(L1)-h)*(1/w0)[None, :])[0])
    W = .9*lo*W0; w = np.sqrt(W); S = W.sum()*L2; R = np.empty((L2, L1, L1), np.float32); no = 0; mn = 9
    for i, h in enumerate(H):
        l, u = np.linalg.eigh(h); f = lambda g: (u*g(l))@u.T; c1, c2, p = f(F.c1), f(F.c2), f(F.p); D = 4*np.eye(L1)-h; X = c2*w; Q2 = X@p@X.T; Q = (c1*W)@c1+Q2
        R[i] = Q-np.diag(W)+(W[:, None]*D+D*W[None, :])/12-(w[:, None]*f(lambda t: F.c1(t)**2*(4-t)/6))*w[None, :]
        U = D+zeta*np.eye(L1)-.9*Q; no += .75*np.trace(Q2@np.linalg.solve(U, Q2)@((1/w)[:, None]*f(lambda t: 1/F.G(t))*(1/w)[None, :])); mn = min(mn, np.linalg.eigvalsh(U)[0])
    K = np.abs(np.fft.ifft(R, axis=0)).sum(0); return K.sum()*L2/S, no/S, .75*F.n**2, mn, W.max()
for m in (1.6, .8):
    for L1 in (32, 64, 128): e, no, b, mn, wm = go(m, L1); print("m %.1f L1 %3d max W %.4f: error %.4f x sum W; noise at sigma = .9: %.4f, bound %.4f; smallest eigenvalue of U %.1e"%(m, L1, wm, e, no, b, mn), flush=True)
e, no, b, mn, wm = go(1.6, 128, True); print("CONTROL rough W, L1 128: error %.4f x sum W; noise %.4f, bound %.4f"%(e, no, b))
print("RESULT one_smooth, memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
