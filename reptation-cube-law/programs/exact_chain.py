"""Short chains, solved numerically (floating point; a test, not part of any proof).
usage: python3 exact_chain.py [nmax]        default 12, memory below 200 MB
Part 1: the generator on all words of n links is built directly; its gap is compared with the smaller one of
        lambda_n (tagged link) and gamma_n (occupation variables), Lemma 2.1.
Part 2: gap and viscosity for n = 4, ..., nmax:  1+r_n = gap z n^2 W/pi^2,  R_n = V_n 12/(z n^2 W),  and the excursion quantity E
        (script E in the paper) with the remainders in Propositions 5.2 and 5.5. P is the quantity of Lemma 5.3."""
import sys, math
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl

def words(n, z):
    """gap of the full chain on {0,...,z}^n (all rates 1, uniform stationary law)"""
    r = z + 1; N = r**n; s = np.arange(N); d = [(s // r**y) % r for y in range(n)]; I = []; J = []
    for y in range(n - 1):
        m = (d[y] == 0) != (d[y + 1] == 0)
        I.append(s[m]); J.append((s + (d[y + 1] - d[y]) * r**y + (d[y] - d[y + 1]) * r**(y + 1))[m])
    for y in (0, n - 1):
        m = d[y] > 0; full, empty = s[m], (s - d[y] * r**y)[m]; I += [full, empty]; J += [empty, full]
    I = np.concatenate(I); J = np.concatenate(J)
    A = sp.csr_matrix((np.ones(len(I)), (I, J)), shape=(N, N)); L = sp.diags(np.asarray(A.sum(1)).ravel()) - A
    if N <= 1300: return np.linalg.eigvalsh(L.toarray())[1]
    return np.sort(sl.eigsh(L.tocsc(), k=2, sigma=-1e-3, return_eigenvectors=False))[1]

class Tagged:
    """occupation variables and one tagged particle, killed when it leaves; matrix symmetrised with sqrt(mu)"""
    def __init__(self, n, z):
        r = z + 1.; rho = z / r; e0 = np.arange(2**n); occ = ((e0[:, None] >> np.arange(n)) & 1).astype(bool)
        num = -np.ones((2**n, n), dtype=np.int64); num[occ] = np.arange(occ.sum()); e, x = np.nonzero(occ); me = num[e, x]; N = len(e)
        diag = np.zeros(N); I = []; J = []; V = []
        for y in range(n - 1):
            m = occ[e, y] != occ[e, y + 1]; t = e ^ (3 << y); nx = np.where(x == y, y + 1, np.where(x == y + 1, y, x))
            I.append(me[m]); J.append(num[t[m], nx[m]]); V.append(np.ones(m.sum())); diag[m] += 1
        for y in (0, n - 1):
            m = occ[e, y]; diag[m] += 1; k = m & (x != y); t = e ^ (1 << y)
            I.append(me[k]); J.append(num[t[k], x[k]]); V.append(np.full(k.sum(), math.sqrt(z)))
            m = ~occ[e, y]; diag[m] += z; I.append(me[m]); J.append(num[t[m], x[m]]); V.append(np.full(m.sum(), math.sqrt(z)))
        self.H = sp.diags(diag) - sp.csr_matrix((np.concatenate(V), (np.concatenate(I), np.concatenate(J))), shape=(N, N))
        c = occ.sum(1); mu = rho**c * (1 - rho)**(n - c); self.sq = np.sqrt(mu[e]); self.P = sp.diags(1 / self.H.diagonal())
        W = n - 1 + 2 / r; w = 1 / W; a = 1 - w / r - w * np.arange(n)
        self.X = (occ @ a)[e] - rho * n / 2; self.left = (x == 0) * 1.; self.right = (x == n - 1) * 1.
        self.n, self.z, self.rho, self.W, self.w = n, z, rho, W, w
    def G(self, f, start=None):
        """(-L_1)^(-1) f"""
        v, info = sl.cg(self.H, self.sq * f, x0=start, rtol=1e-11, maxiter=50000, M=self.P); assert info == 0
        return v / self.sq
    def lowest(self):
        v = self.sq / np.linalg.norm(self.sq); l = 0
        for _ in range(80):
            u, info = sl.cg(self.H, v, x0=None if l == 0 else v / l, rtol=1e-11, maxiter=50000, M=self.P); assert info == 0
            new = 1 / (u @ v); v = u / np.linalg.norm(u)
            if abs(new - l) < 1e-11 * new: break
            l = new
        return new

def walk(n, z):
    M = 2 * np.eye(n) - np.eye(n, k=1) - np.eye(n, k=-1); M[0, 0] = M[-1, -1] = z + 2
    return np.linalg.eigvalsh(M)[0]

if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12; ok = True
    for z, top in ((2, 8), (3, 6), (4, 5)):
        for n in range(3, top + 1):
            g = words(n, z); l = Tagged(n, z).lowest(); k = walk(n, z); good = abs(g - min(l, k)) < 1e-8; ok &= good
            print("WORDS z=%d n=%d gap=%.10f lambda_n=%.10f gamma_n=%.6f %s" % (z, n, g, l, k, "equal" if good else "DIFFERENT"), flush=True)
    for z in (2, 4, 6):
        for n in range(4, nmax + 1):
            c = Tagged(n, z); mu = c.sq**2; T = c.G(np.ones(len(mu))); I = mu @ T; l = c.lowest(); rho, W, w = c.rho, c.W, c.w
            unit = z * n * n * W; g = l * unit / math.pi**2; R = I / (rho * n) * 12 / unit; Sb = rho * n / 2; qb = 2 * rho * (1 - rho) * w
            m1 = mu * c.left; GX = c.G(c.left * c.X); PL = c.G(c.left); E = 2 * (m1 @ (c.X**2 * PL) - m1 @ (c.X * GX)); P = m1 @ c.G(c.right)
            nuX = (m1 * T) @ c.X; ok &= abs((m1 @ T) / Sb - 1) < 1e-8
            print("CHAIN z=%d n=%d gap=%.8f 1+r_n=%.6f tau ratio=%.6f R_n=%.6f (1+r_n)R_n^(2/3)=%.5f | E*sqrt(n)=%.4f P*n^2=%.3f n*rem(Prop 5.2)=%.3f rem(Prop 5.5)=%.3f"
                  % (z, n, l, g, 1 / g, R, g * R**(2 / 3), E * n**.5, P * n * n, n * (R - 1 - 12 * nuX / (rho * n)**2), qb * nuX + (Sb - .5) * E), flush=True)
    print("RESULT exact_chain", "passed" if ok else "FAILED"); sys.exit(0 if ok else 1)
