"""Tests by exact diagonalization, electrons with spin on 5 sites (1024 states), t = 1; largest |correlation| / bound must stay below 1.
(i) ring, random long-range interactions, unequal hopping; (ii) open chain with random pair fields and hopping at the end sites only; (iii) uniform
pair field; (iv) Proposition 4: sum over chains; (v) lemma on lists: local sums against Q_o and Q_c."""
import numpy as np
from scipy.linalg import expm
from kappa_value import kappa
L = 5; n = 2*L; dim = 2**n; rng = np.random.default_rng(7); occ = np.array([[(s >> j) & 1 for j in range(n)] for s in range(dim)]); S = np.arange(dim)
def ann(j):
    M = np.zeros((dim, dim)); s = S[(S >> j) & 1 == 1]; M[s ^ (1 << j), s] = [(-1)**bin(x & ((1 << j)-1)).count("1") for x in s]; return M
c = [ann(j) for j in range(n)]; bonds = [(x, (x+1) % L) for x in range(L)]; K = lambda o, x, y: -(c[o+x].T@c[o+y]+c[o+y].T@c[o+x])
def av(H, b, ops):
    w, V = np.linalg.eigh(H); p = np.exp(-b*(w-w[0])); p /= p.sum(); r = (V*p)@V.conj().T; return [abs(np.sum(r.T*O)) for O in ops]
W = lambda: np.einsum('si,ij,sj->s', occ, rng.normal(size=(n, n))*np.exp(rng.uniform(-4, 2.5)), occ)
D = [c[L+x]@c[x] for x in range(L)]; ok = True
for b in (.3, .6, 1.):
    k1, k2 = kappa(b, 300, 80), kappa(2*b, 300, 80); r1 = r2 = 0
    for r in range(20):
        H = sum(K(0, *e) for e in bonds)+rng.uniform(0, 3)*sum(K(L, *e) for e in bonds)+np.diag(W())
        v = av(H, b, [D[0].T@D[1], D[0].T@D[2], c[0].T@c[1], c[0].T@c[2], c[0].T@c[L]@c[L+2].T@c[2]]); r1 = max(r1, *(q/(k2*k1**(e-1)) for q, e in zip(v, (1, 2, 1, 2, 2))))
        z = rng.normal(size=4)+1j*rng.normal(size=4); z *= np.exp(rng.uniform(0, 2)); G = z[0]*D[0]+z[1]*D[4]+z[2]*c[L]@c[1+3]+z[3]*c[0].T@c[L]
        H = sum(K(0, *e)+K(L, *e) for e in bonds[:4])+np.diag(W())+0j+G+G.conj().T
        v = av(H, b, [D[2], D[1], c[1].T@c[L+1]]); r2 = max(r2, v[0]/(k2*k1), v[1]/k2, v[2]/k2)
    print("beta t", b, "kappa", round(k1, 3), round(k2, 3), "(i) %.4f (ii) %.4f" % (r1, r2), flush=True); ok &= max(r1, r2) < 1
b = .7; r3 = 0; h1 = (1.29-b)/b; k0 = kappa(2*b+b*h1, 300, 80)
for r in range(20):
    h = h1*rng.uniform(.01, 1); H = sum(K(0, *e)+K(L, *e) for e in bonds)+np.diag(W())-h*sum(x+x.T for x in D); r3 = max(r3, av(H, b, [D[0]])[0]/(k0*h/h1))
print("(iii) uniform pair field: %.4f" % r3, flush=True); ok &= r3 < 1
kk = 2*np.pi*np.arange(L)/L; dd = np.diag((occ[:, :L]*occ[:, L:]).sum(1).astype(float)); NN = np.diag(occ.sum(1).astype(float)); r4 = 0
for b, U, mu in ((1., 1.6, .3), (1., -1.6, -.4), (.5, -4., 0.), (2., -.8, 1.), (2., .8, 1.)):
    nt = 60; tau = (np.arange(nt)+.5)*b/nt; e = -2*np.cos(kk)-mu
    C = np.array([[abs(np.sum(np.cos(kk*x)*np.exp(-t*e)/(1+np.exp(-b*e)))/L) for t in tau] for x in range(L)]); a = abs(U)/2; assert a*C.sum()*b/nt < 1
    F = np.real(np.fft.ifft2(np.fft.fft2(C)/(1-a*np.fft.fft2(C)*b/nt))).max(1)
    v = av(sum(K(0, *q)+K(L, *q) for q in bonds)+U*dd-(mu+U/2)*NN, b, [D[0].T@D[1], D[0].T@D[2], c[0].T@c[1], c[0].T@c[2]]); r4 = max(r4, *(q/F[x] for q, x in zip(v, (1, 2, 1, 2))))
print("(iv) correlation / sum over chains: %.4f" % r4, flush=True); ok &= r4 < 1
A = np.array([[0, 1, 1, 0], [1, 0, 0, 1], [1, 0, 0, 1], [0, 1, 1, 0.]]); up = np.zeros((4, 4)); up[0, 1] = up[2, 3] = 1; dn = np.zeros((4, 4)); dn[0, 2] = dn[1, 3] = 1
op = [(up, -1, 0), (up.T, 1, 0), (dn, 0, -1), (dn.T, 0, 1)]; w1 = w2 = 0
for _ in range(1500):
    k = rng.integers(1, 7); J = rng.integers(0, 4, k); a = np.exp(rng.uniform(-2, 1.2)); u = np.exp(rng.uniform(-2, 3)); s = np.sort(rng.random(k)) if rng.random() < .5 else np.sort(rng.choice(rng.random(3), k))
    E = lambda l: expm(l*(np.diag([0, -u, -u, 0.])+a*A)); M = np.eye(4); t = 0
    for o, x in zip(J, s): M = op[o][0]@E(x-t)@M; t = x
    v = np.trace(E(1-t)@M); R = np.sqrt(u*u/4+4*a*a); q = (sum(op[o][1] for o in J), sum(op[o][2] for o in J))
    if k % 2: w1 = max(w1, v/(2*a/R*np.exp(-u/2)*np.sinh(R)))
    elif q != (0, 0): w2 = max(w2, v/(.5*(2*np.exp(-u/2)*np.cosh(R)-1-np.exp(-u))))
print("(v) lists: odd %.6f, even and charged %.6f" % (w1, w2)); ok &= max(w1, w2) < 1+1e-9
print("RESULT test_exact:", "PASSED" if ok else "FAILED")
