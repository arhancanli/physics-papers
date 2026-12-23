# Data of the two figures, and Table 1 once more in floating point with a_3 = 0.0034477 (nothing here is used in a proof).  usage: figures.py
# Figure 1: minima of  weight * sum_b |psi_x - e^{iA_b} psi_y|^2 + sum_p B_p^2  over fields with flux 2 pi k through an L x L torus and over unit vectors psi_x in C^4,
# as points X = sqrt(M/(2|k|)), Y = sqrt(sum B^2/|k|)/(2 pi).  The flux inequality says X + Y >= 1.
import numpy as np
from scipy.optimize import minimize
from scipy.integrate import quad
rng = np.random.default_rng(7); pi = np.pi
def f(z, L, N, k, w, parts=False):
    n = L*L; A = z[:2*n].reshape(2, L, L); v = (z[2*n:2*n+n*N]+1j*z[2*n+n*N:]).reshape(L, L, N); r = np.linalg.norm(v, axis=2, keepdims=True); u = v/r
    B = A[0]+np.roll(A[1], -1, 0)-np.roll(A[0], -1, 1)-A[1]; B[0, 0] += 2*pi*k; gA = np.zeros_like(A); G = np.zeros_like(u); M = 0.
    for m in (0, 1):
        t = np.exp(1j*A[m])[:, :, None]*np.roll(u, -1, m); e = u-t; M += np.sum(abs(e)**2); gA[m] = 2*np.sum((e.conj()*(-1j)*t).real, 2); G += 2*e-2*np.roll(np.exp(-1j*A[m])[:, :, None]*e, 1, m)
    Q = np.sum(B**2)
    if parts: return M, Q
    G = (G-u*np.sum((u.conj()*G).real, 2, keepdims=True))/r; gB = np.array([2*(B-np.roll(B, 1, 1)), 2*(np.roll(B, 1, 0)-B)])
    return w*M+Q, np.concatenate([(w*gA+gB).ravel(), (w*G.real).ravel(), (w*G.imag).ravel()])
z = rng.normal(size=2*16+2*16*4); h = rng.normal(size=z.size)*1e-6; assert abs((f(z+h, 4, 4, 1, .7)[0]-f(z-h, 4, 4, 1, .7)[0])/2-f(z, 4, 4, 1, .7)[1]@h) < 1e-9
worst = 9
for L, k in ((12, 1), (8, 4)):
    W = (.02, .1, .3, 1, 2, 3, 4, 6, 8, 10, 14, 20, 30, 60, 200, 1000); best = {}
    n = 2*L*L; b = 2*pi*k/L**2; i = np.arange(L); U = np.zeros((2, L, L)); U[1] = b*i[:, None]; U[0][-1] = -b*L*i; U = np.roll(U, 1, (1, 2))
    flat = np.concatenate([np.ones(L*L*4), np.zeros(L*L*4)])
    def go(w, z0):                                              # keep the lowest minimum found for this weight
        s = minimize(f, z0, args=(L, 4, k, w), jac=True, method="L-BFGS-B", options=dict(maxiter=4000, maxfun=8000, ftol=1e-14))
        if w not in best or s.fun < best[w].fun: best[w] = s
    for w in W:                                                 # two random starts, one near the uniform field, one near A = 0 (all flux in one plaquette), one from the weight before
        for r in range(2): go(w, np.concatenate([rng.normal(size=n)*.3, rng.normal(size=n*4)]))
        go(w, np.concatenate([U.ravel()+rng.normal(size=n)*.02, rng.normal(size=n*4)])); go(w, np.concatenate([np.zeros(n), flat])+rng.normal(size=n*5)*.05)
        if w != W[0]: go(w, best[W[W.index(w)-1]].x)
    for w in W[-2::-1]: go(w, best[W[W.index(w)+1]].x)          # and back
    pts = []
    for w in W:
        M, Q = f(best[w].x, L, 4, k, w, True); X, Y = np.sqrt(M/2/k), np.sqrt(Q/k)/2/pi; worst = min(worst, X+Y); pts.append((X, Y))
    print("L", L, "k", k, " ".join("(%.3f,%.3f)" % p for p in pts), flush=True)
print("smallest X + Y: %.4f (must be at least 1)" % worst)
Y3 = .4722270917; nu = 12**.25*Y3; kap = np.sqrt(5)/(2*12**.25)
g = lambda s, nu: .5*quad(lambda x: 1/(1+kap*np.log(1/(1-x))), 0, s)[0]-nu*(1-np.sqrt(1-s))
print("g(s):", " ".join("(%.3f,%.6f)" % (s, 1000*g(s, nu)) for s in np.arange(0, .2601, .01)))
print("H_0:", ["g^2=%g: %.5g" % (q, 1/(1/pi+pi/(q*.0034477))) for q in (.01, .1, 1, 10, 100, 1000, 1e4)])
print("RESULT figure data written" if worst >= 1-1e-6 else "RESULT PROBLEM")
