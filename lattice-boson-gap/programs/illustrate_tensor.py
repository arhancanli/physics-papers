# Floating-point illustration, not part of the proof.  Written separately from illustrate_fock.py: tensor products, no Fock-space operators.
# usage: python3 -I illustrate_tensor.py lemmas | full LIST | graphene
#   lemmas:    Lemmas 4.1 and 4.2 for k = 2, 3 on random examples
#   full:      the full hopping model on small tori: exact sizes ||(D xi)_i||^2 against A_i of Lemmas 7.4, 7.5; gaps against E_*
#   graphene:  extrema of the operator G for the chiral model of twisted bilayer graphene at its first magic angle
import sys, math, itertools
import numpy as np
def symmetric(d, N):
    D = d**N; P = np.zeros((D, D)); ix = np.arange(D).reshape((d,)*N)
    for p in itertools.permutations(range(N)): P[np.arange(D), ix.transpose(p).ravel()] += 1
    w, v = np.linalg.eigh(P/math.factorial(N)); return v[:, w > .5]
def legs(k, S, d, N):
    s = len(S); A = np.kron(k, np.eye(d**(N-s))).reshape((d,)*(2*N)); o = list(S)+[i for i in range(N) if i not in S]; o = list(np.argsort(o)); return A.transpose(o+[N+i for i in o]).reshape(d**N, d**N)
def lemmas():
    rng = np.random.default_rng(11); bad = 0
    print('k modes N rank b-a | gap of H0, gap of H | sum C_l = H^2, C_0 >= 0, S_1 >= 0, C_k <= H, Lemma 4.2')
    for d, N, k, rk in ((2, 4, 2, 1), (3, 4, 2, 2), (3, 4, 2, 4), (2, 5, 3, 1), (2, 6, 3, 2)):
        for sp in (.05, .2, .5):
            V = {n: symmetric(d, n) for n in range(k, N+1)}; W = V[k]; X = W@(rng.normal(size=(W.shape[1], rk))+1j*rng.normal(size=(W.shape[1], rk))); q, _ = np.linalg.qr(X); Pi = q@q.conj().T
            H = lambda h, n: sum(V[n].T@legs(h, S, d, n)@V[n] for S in itertools.combinations(range(n), k))
            def gap(A): e = np.linalg.eigvalsh(A); return e[e > 1e-9][0]
            D = min(gap(H(Pi, n)) for n in range(k, N+1)); Y = rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)); w, v = np.linalg.eigh(Y+Y.conj().T)
            M = (v*np.exp(-(w-w[0])/(w[-1]-w[0])*sp/2))@v.conj().T; tau = math.exp(sp)-1; Mk = M
            for _ in range(k-1): Mk = np.kron(Mk, M)
            h = Mk@Pi@Mk; HM = H(h, N); subs = list(itertools.combinations(range(N), k)); hS = [legs(h, S, d, N)@V[N] for S in subs]; C = [np.zeros((V[N].shape[1],)*2, complex) for _ in range(k+1)]
            for a, S in enumerate(subs):
                for b, T in enumerate(subs): l = len(set(S) & set(T)); C[l] = C[l]+hS[a].conj().T@hS[b]
            m = lambda A: np.linalg.eigvalsh((A+A.conj().T)/2)[0] > -1e-9
            r = [np.abs(sum(C)-HM@HM).max() < 1e-9, m(C[0]), m(sum(l*C[l] for l in range(k+1))), m(HM-C[k]), m(sum((1+tau)**l*C[l] for l in range(k+1))-D*HM)]; bad += not all(r)
            print(k, d, N, rk, sp, '| %.4f %.4f |' % (D, gap(HM)), *('yes' if z else 'NO' for z in r))
    return bad
def one(L1, L2, Nf, N, k):
    S = L1*L2; phi = Nf/S; pts = [(x, y) for x in range(L1) for y in range(L2)]; J = np.zeros((S, S), complex)
    for i, (x, y) in enumerate(pts):
        for j, (u, v) in enumerate(pts):
            for n in range(-4, 5):
                for m in range(-4, 5):
                    dx, dy = x-u-n*L1, y-v-m*L2; J[i, j] += (-1)**((dx+dy+dx*dy+Nf*n*m) % 2)*math.exp(-np.pi/2*(1-phi)*(dx*dx+dy*dy))*np.exp(-1j*np.pi*phi*(x*(v+m*L2)-y*(u+n*L1)-n*L1*v+m*L2*u))
    e, V = np.linalg.eigh(J); P = V[:, :Nf]@V[:, :Nf].conj().T; Db = e[Nf]; B = list(itertools.combinations_with_replacement(range(S), N)); ix = {b: i for i, b in enumerate(B)}; dim = len(B)
    def second(X):
        A = np.zeros((dim, dim), complex)
        for c, b in enumerate(B):
            for q in set(b):
                nq = b.count(q); r = list(b); r.remove(q)
                for p in range(S): A[ix[tuple(sorted(r+[p]))], c] += X[p, q]*math.sqrt(nq*(r.count(p)+1))
        return A
    T = second(J); nh = np.linalg.eigh(second(np.eye(S)-P)); low = nh[1][:, nh[0] < 1e-8]; D = np.array([sum(math.comb(b.count(s), k) for s in set(b)) for b in B], float)
    w, U_ = np.linalg.eigh(low.conj().T@(D[:, None]*low)); sel = w > 1e-8; g = w[sel][0]; z = int(np.sum(~sel)); Y = D[:, None]*(low@(U_[:, sel]/w[sel])); co = nh[1].conj().T@Y; nn = np.rint(nh[0]).astype(int)
    a = [np.linalg.norm(co[nn == i], 2)**2 if np.any(nn == i) else 0 for i in range(k+1)]; f = 1-phi
    A = [1, 2/phi+(2+4*phi)/g, f/g] if k == 2 else [1, 1.8/phi+(21.6*phi+90*phi**2)/g, f*(.72/phi**2+(8.64+14.4*phi)/g), f*f/g]
    E = lambda U: 1/(1/(U*g)+(1+sum(A[i]/i for i in range(1, k+1)))/Db); out = []
    for U in (1, 1e4): s = np.linalg.eigvalsh(T+np.diag(U*D)); out += [int(np.sum(s < 1e-6)), s[s > 1e-6][0], E(U)]
    ok = all(a[i] <= A[i]*(1+1e-9) for i in range(k+1)) and out[1] >= out[2] and out[4] >= out[5] and out[0] == out[3] == z
    print('k', k, 'torus', L1, 'x', L2, 'phi %.4f' % phi, 'N', N, '| zero-energy states', z, '| gap of H_P %.4f' % g, '| exact', *('%.2f' % q for q in a[1:]), '| allowed', *('%.1f' % q for q in A[1:]), '| gap U=1: %.4f >= %.5f, U=10000: %.4f >= %.5f' % (out[1], out[2], out[4], out[5]), 'ok' if ok else 'FAIL', flush=True)
    return not ok
CASES = {'two': ((4, 3, 4, 2, 2), (4, 4, 4, 2, 2), (4, 3, 4, 3, 2), (4, 4, 4, 3, 2), (6, 3, 6, 3, 2)), 'three': ((4, 3, 4, 3, 3), (4, 3, 3, 4, 3), (4, 3, 4, 4, 3))}
def graphene(al=.58566356, L=6, n=96):
    q0 = np.array([0, -1.]); b1 = np.array([3**.5/2, 1.5]); b2 = np.array([-3**.5/2, 1.5]); om = np.exp(2j*np.pi/3); G = [(m, k) for m in range(-L, L+1) for k in range(-L, L+1)]; I = {g: i for i, g in enumerate(G)}; K = len(G); D = np.zeros((2*K, 2*K), complex)
    for (m, k), i in I.items():                          # zero mode of the chiral operator at the corner of the Brillouin zone, plane waves
        g = m*b1+k*b2; D[i, i] = g[0]+1j*g[1]; h = g+q0; D[K+i, K+i] = h[0]+1j*h[1]
        for j, (u, v) in enumerate(((0, 0), (1, 0), (0, 1))):
            if (m+u, k+v) in I: D[i, K+I[(m+u, k+v)]] += al*om**j
            if (m-u, k-v) in I: D[K+i, I[(m-u, k-v)]] += al*om**j
    _, s, vh = np.linalg.svd(D); z = vh[-1].conj(); a1 = 2*np.pi*np.array([1/3**.5, 1/3]); a2 = 2*np.pi*np.array([-1/3**.5, 1/3]); x = (np.arange(n)+.5)/n; X, Y = np.meshgrid(x, x, indexing='ij'); R = X[..., None]*a1+Y[..., None]*a2
    f1 = sum(z[i]*np.exp(1j*(R@(m*b1+k*b2))) for (m, k), i in I.items()); f2 = sum(z[K+i]*np.exp(1j*(R@(m*b1+k*b2+q0))) for (m, k), i in I.items()); rho = abs(f1)**2+abs(f2)**2; l2 = abs(a1[0]*a2[1]-a1[1]*a2[0])/(2*np.pi); best = None
    for r0 in ((a1+2*a2)/3, (2*a1+a2)/3):               # divide by the density of the lowest-Landau-level function with the same zero
        p0 = sum((-1)**((m*k+m+k) % 2)*np.exp(-l2*((m*b1+k*b2)@(m*b1+k*b2))/4)*np.exp(1j*((R-r0)@(m*b1+k*b2))) for m in range(-7, 8) for k in range(-7, 8)).real; w = rho/p0; w /= w.mean()
        if best is None or w.max()/w.min() < best.max()/best.min(): best = w
    c = np.fft.fft2(best)/n**2; T = np.linspace(0, 2*np.pi, 241); t1, t2 = np.meshgrid(T, T, indexing='ij'); g = np.zeros((241, 241))
    for m in range(-6, 7):
        for k in range(-6, 7): g = g+(c[m % n, k % n]*np.exp(-1j*np.pi*(m+k)/n)*np.exp(-l2*((m*b1+k*b2)@(m*b1+k*b2))/4)*(-1)**((m*k) % 2)*np.exp(1j*(m*t1+k*t2))).real
    print('weight |f|^2, mean 1: min %.3f max %.3f' % (best.min(), best.max())); print('spectrum of G: [%.3f, %.3f], tau = %.3f' % (g.min(), g.max(), g.max()/g.min()-1)); return s[-1] > 1e-9
a = sys.argv[1]; f = lemmas() if a == 'lemmas' else graphene() if a == 'graphene' else sum(one(*c) for c in CASES[sys.argv[2]])
print('RESULT', *sys.argv[1:], 'OK' if not f else 'FAIL'); sys.exit(bool(f))
