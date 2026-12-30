# Program 2, separate in method: no Fock space. Trotter form of the model; the attraction is written with a sum over Ising fields s = +-1 on every site
# and time slice, ALL of them are summed, and for each field the electrons are free (n x n matrices, Wick's theorem as determinants).
# The discrete-time model satisfies the hypotheses of the paper exactly, so every inequality must hold without a time-step error.
# usage: fields.py test SEED | fields.py control      (control: the same complex hopping for both spins, i.e. a magnetic flux; must FAIL)
import sys, math, itertools
import numpy as np
def per(M): return sum(math.prod(M[i, p[i]] for i in range(len(M))) for p in itertools.permutations(range(len(M)))) if len(M) else 1.
def ring(n): return -np.array([[1.*((x-y) % n in (1, n-1)) for x in range(n)] for y in range(n)])
def model(A, U, delta, slices, same=False):
    n = len(U); e, v = np.linalg.eigh(A); hop = (v*np.exp(-delta*e)) @ v.conj().T; lam = np.arccosh(np.exp(delta*U/2))
    s = np.array(list(itertools.product((1., -1.), repeat=n*slices))).reshape(-1, slices, n); M = np.broadcast_to(np.eye(n, dtype=complex), (len(s), n, n)); lw = np.zeros(len(s))
    for l in range(slices):
        M = np.exp(lam*s[:, l]+delta*U/2)[:, :, None]*(hop @ M); lw -= (lam*s[:, l]+delta*U/2).sum(1)
    det = np.linalg.det(np.eye(n)+M); g = np.swapaxes(np.linalg.solve(np.eye(n)+M, M), 1, 2)      # g[y,x] = <a*_y a_x>
    w = np.exp(lw)*det*(det if same else det.conj()); w = w/w.sum(); return w, g
def legs(g, W1, X1, W2, X2):
    """one spin, one field: <a*_X2 a_W2 a*_W1 a_X1> as a determinant of contractions (up to a sign that is the same for all fields)"""
    cr = [(y, 0) for y in X2]+[(y, 2) for y in W1]; an = [(x, 1) for x in W2]+[(x, 3) for x in X1]
    if not cr: return np.ones(len(g), complex)
    C = np.stack([np.stack([g[:, y, x]-(x == y)*(tx < ty) for x, tx in an], -1) for y, ty in cr], -2); return np.linalg.det(C)
def run(w, g, rng, n, same=False):
    c = (lambda z: z) if same else np.conj; G = np.einsum('s,syx,syx->yx', w, g, c(g)); h = np.eye(n)-np.swapaxes(g, 1, 2); Gc = np.einsum('s,syx,syx->yx', w, h, c(h))
    assert same or G.real.min() > -1e-12; G, Gc = abs(G), abs(Gc); out = [0., 0., 0.]
    f, q = rng.uniform(.05, 1, (2, n)); C = (q[None, :, None]*g*f[None, None, :]) @ np.swapaxes(c(g), 1, 2); ev = np.linalg.eigvals(C)    # Cauchy-Binet: sum over fields of det(1+sC)
    e = [np.ones(len(w), complex)]+[np.zeros(len(w), complex) for _ in range(n)]
    for j in range(n):
        for k in range(n, 0, -1): e[k] = e[k]+ev[:, j]*e[k-1]
    ek = [abs((w*x).sum()) for x in e]
    for k in range(2, n+1):
        if ek[k] > 1e-13: out[0] = max(out[0], ek[k]/(math.comb(n, k)*(ek[1]/n)**k))
    for _ in range(60):
        S = []
        for _spin in (0, 1): p = int(rng.integers(0, 3)); S.append([list(rng.choice(n, k, replace=False)) for k in (0, p, 0, p)])
        if len(S[0][1])+len(S[1][1]) == 0: continue
        l = abs((w*legs(g, *S[0])*c(legs(g, *S[1]))).sum()); r = math.sqrt(math.prod(len(X)**len(X)/math.factorial(len(X))*per(G[np.ix_(Y, X)]) for _, X, _, Y in S))
        if r > 1e-11: out[1] = max(out[1], l/r)
    for _ in range(60):
        S = []; r = 1.
        for _spin in (0, 1):
            p = int(rng.integers(-2, 3)); a, b = (int(rng.integers(max(0, -p), 3-max(0, p))) for _ in (0, 1)); W1, X1, W2, X2 = [list(rng.choice(n, k, replace=False)) for k in (a, a+p, b, b+p)]
            S.append((W1, X1, W2, X2)); eps = max([G[y, x] for y in X2 for x in X1]+[Gc[y, x] for y in W2 for x in W1]+[0.]); K = len(X1)+len(W2); r *= (K**K if K else 1)*(min(eps, 1.)**abs(p) if p else 1.)
        l = abs((w*legs(g, *S[0])*c(legs(g, *S[1]))).sum())
        if r > 1e-22: out[2] = max(out[2], l/math.sqrt(r))
    return out
if __name__ == "__main__":
    if sys.argv[1] == "test":
        rng = np.random.default_rng(int(sys.argv[2])); top = np.zeros(3); used = 0
        for n, slices, cnt in ((3, 3, 14), (4, 2, 14), (4, 3, 8), (5, 2, 8), (6, 2, 4)):
            for t in range(cnt):
                A = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))*(t % 2); A = (A+A.conj().T)/2; U = rng.uniform(0, 6, n); A += np.diag(U/2-rng.normal(size=n))
                w, g = model(A, U, rng.choice([.1, .4, 1.]), slices); top = np.maximum(top, run(w, g, rng, n)); used += 1
        print("systems %d (3 to 6 sites, up to 4096 fields each): largest quotient: k pairs %.4f, Theorem 2 %.4f, Theorem 3 %.4f" % (used, *top)); print("RESULT", "OK" if top.max() <= 1+1e-9 else "VIOLATION")
    else:
        A = ring(4).astype(complex); A[3, 0] *= 1j; A[0, 3] *= -1j; U = np.full(4, 1.); w, g = model(A, U, 1., 3, True)      # U = 1, beta = 3, mu = 1/2 from the symmetric point (as in fock.py control flux), three slices
        l = abs((w*g[:, 2, 0]*g[:, 3, 1]).sum()); G = abs(np.einsum('s,syx->yx', w, g**2)); r = math.sqrt(G[2, 0]*G[3, 1])
        print("quarter flux quantum through the square, felt alike by both spins: electron pair on a bond %.3e, bound %.3e, quotient %.3g" % (l, r, l/r)); print("RESULT", "VIOLATION" if l > r else "OK")
