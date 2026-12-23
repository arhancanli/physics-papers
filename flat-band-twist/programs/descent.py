# Search for a counterexample to Conjecture 1.9: gradient descent on (lowest level on V_k)/(lowest level on V_1) over lists of N vectors f_x in C^M
# with weights |f_x|^2.  The lowest level is smoothed (parameter beta).  One local search per call.  usage: descent.py M N k SEED
import sys, numpy as np
from scipy.optimize import minimize
from electrons import annihilate, top
M, N, k, seed = map(int, sys.argv[1:]); rng = np.random.default_rng(seed); E = {q: np.einsum('mpa,npb->mnab', annihilate(M, q), annihilate(M, q)) for q in (1, k)}
def form(F, q):
    w = (abs(F)**2).sum(1); n = np.einsum('xi,xj,ijab->xab', F, F.conj(), E[q], optimize=True); D = n.shape[1]; B = top(M, q); S = np.einsum('x,xab,xbc->ac', 1/w, n, n, optimize=True); I = np.eye(D)
    K = np.kron(S, I) + np.kron(I, S.T) - 2*np.einsum('x,xac,xdb->abcd', 1/w, n, n, optimize=True).reshape(D*D, D*D); return w, n, B, B.T@K@B
def smooth(F, q, beta):
    w, n, B, K = form(F, q); D = n.shape[1]; e, U = np.linalg.eigh(K); p = np.exp(-beta*(e-e[0])); val = e[0] - np.log(p.sum())/beta; p /= p.sum(); G = np.zeros_like(F)
    for l in np.nonzero(p > 1e-9)[0]:
        psi = (B@U[:, l]).reshape(D, D); C = n@psi - psi@n; Ch = C.conj().transpose(0, 2, 1); Y = psi@Ch - Ch@psi; Y = (Y + Y.conj().transpose(0, 2, 1))/2
        G += p[l]*(4*np.einsum('xi,ijab,xba->xj', F, E[q], Y, optimize=True)/w[:, None] - 2*F*((abs(C)**2).sum((1, 2))/w**2)[:, None])
    return val, G                           # d val = Re <G, dF>
def objective(z, beta):
    F = z[:N*M].reshape(N, M) + 1j*z[N*M:].reshape(N, M); (a, A), (b, B) = smooth(F, k, beta), smooth(F, 1, beta)
    if min(a, b) <= 0: return 50., 0*z
    G = A/a - B/b; return np.log(a/b), np.concatenate([G.real.ravel(), G.imag.ravel()])
z = rng.normal(size=2*N*M); d = rng.normal(size=z.size); num = (objective(z+1e-5*d, 40)[0] - objective(z-1e-5*d, 40)[0])/2e-5; assert abs(num - objective(z, 40)[1]@d) < 1e-5*max(1, abs(num))
z = (rng.normal(size=(2, N, M))*np.exp(.7*(seed % 3)*rng.normal(size=(1, N, 1)))).ravel(); z = z/np.linalg.norm(z)*N**.5
for beta in (30, 200, 2000): z = minimize(objective, z, args=(beta,), jac=True, method='L-BFGS-B', options=dict(maxiter=150)).x
F = z[:N*M].reshape(N, M) + 1j*z[N*M:].reshape(N, M); r = np.linalg.eigvalsh(form(F, k)[3])[0]/np.linalg.eigvalsh(form(F, 1)[3])[0]
print(f'RESULT descent M={M} N={N} k={k}: ratio {r:.4f}, not below 1: {r > 1-1e-7}'); sys.exit(int(r <= 1-1e-7))
