# Floating-point illustration, not part of the proof.  Bosonic and fermionic Fock space, exact diagonalisation.
# usage: python3 -I illustrate_fock.py models | band | projected | chern | four
#   models:    Theorem 1.2 on random finite-dimensional examples
#   band:      Proposition 2.1 on eleven tori
#   projected: the band-projected two-body model on tori at filling 1/2
#   chern:     Chern number of the flat band at six rational fluxes, Bloch matrices, lattice method of Fukui, Hatsugai and Suzuki
#   four:      the full two-body model, 4 bosons on the 6 x 4 torus at flux 1/3, U = t and hard core
import sys, math, itertools
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
def basis(d, N, bos):
    B = list(itertools.combinations_with_replacement(range(d), N) if bos else itertools.combinations(range(d), N)); return B, {b: i for i, b in enumerate(B)}
class Fock:
    def __init__(s, d, bos=True): s.d = d; s.bos = bos; s.c = {}
    def bas(s, N):
        if N not in s.c: s.c[N] = basis(s.d, N, s.bos)
        return s.c[N]
    def ann(s, m, N):                                   # annihilator of mode m, N -> N-1 particles
        B, _ = s.bas(N); C, J = s.bas(N-1); r = []; k = []; x = []
        for j, b in enumerate(B):
            if m in b:
                p = b.index(m); r.append(J[b[:p]+b[p+1:]]); k.append(j); x.append(math.sqrt(b.count(m)) if s.bos else (-1.)**p)
        return sp.csr_matrix((x, (r, k)), shape=(len(C), len(B)))
def lift(F, k, N):                                      # pair operator k on N particles
    d = F.d; dim = len(F.bas(N)[0]); H = np.zeros((dim, dim), complex)
    if N < 2: return H
    A = [(F.ann(q, N-1)@F.ann(p, N)).toarray() for p in range(d) for q in range(d)]; w, v = np.linalg.eigh(k)
    for x, u in zip(w, v.T):
        if abs(x) > 1e-12: M = sum(np.conj(u[i])*A[i] for i in range(d*d)); H += .5*x*M.conj().T@M
    return H
def gap(H): e = np.linalg.eigvalsh(H); return e[e > 1e-9][0]
def models():
    rng = np.random.default_rng(5); bad = 0
    print('kind  modes rank N  b-a  | gap of H0, gap of K, bound (1.5), bound (1.4)')
    for bos, d, rk, N in ((True, 3, 2, 4), (True, 4, 3, 4), (True, 3, 1, 5), (True, 4, 1, 4), (False, 5, 2, 4), (False, 6, 3, 4), (False, 6, 1, 5)):
        for spread in (.05, .15, .4):
            F = Fock(d, bos); X = np.zeros((d*d, d*d))
            for i in range(d):
                for j in range(d): X[i*d+j, j*d+i] = 1
            Y = (np.eye(d*d)+(1 if bos else -1)*X)/2@(rng.normal(size=(d*d, rk))+1j*rng.normal(size=(d*d, rk))); q, _ = np.linalg.qr(Y); Pi = q@q.conj().T
            D = min(gap(lift(F, Pi, n)) for n in range(2, N+1)); Y = rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)); w, v = np.linalg.eigh(Y+Y.conj().T)
            x = (w-w[0])/(w[-1]-w[0])*spread-spread/2+.1*rng.normal(); G = lambda t: (v*np.exp(t*x))@v.conj().T; a, b = x.min(), x.max()
            R = np.kron(G(-.5), G(-.5)); g = gap(lift(F, R@Pi@R, N)); ts = (np.arange(200)+.5)/200
            p = [np.linalg.norm(Pi@np.kron(G(-t), G(-t))@Pi, 2) for t in ts]
            sharp = math.exp(-a-b)*D-(b-a)*np.mean([math.exp(-(a+b)*(1-t))*z for t, z in zip(ts, p)]); simple = (D-math.exp(b-a)+1)*math.exp(-a-b)
            ok = g >= sharp-1e-9 and sharp >= simple-1e-6; bad += not ok
            print('boson  ' if bos else 'fermion', d, rk, N, '%.2f' % spread, '| %.4f %.4f %.4f %.4f' % (D, g, sharp, simple), 'ok' if ok else 'FAIL')
    return bad
def hopping(L1, L2, Nf):                                # the matrix J on the torus L1 x L2 with Nf flux quanta, sum over images
    S = L1*L2; phi = Nf/S; pts = [(x, y) for x in range(L1) for y in range(L2)]; J = np.zeros((S, S), complex)
    for i, (x, y) in enumerate(pts):
        for k, (u, v) in enumerate(pts):
            for n in range(-4, 5):
                for m in range(-4, 5):
                    U, V = u+n*L1, v+m*L2; dx, dy = x-U, y-V
                    J[i, k] += (-1)**((dx+dy+dx*dy+Nf*n*m) % 2)*math.exp(-np.pi/2*(1-phi)*(dx*dx+dy*dy))*np.exp(-1j*np.pi*phi*(x*V-y*U-n*L1*v+m*L2*u))
    return J, phi
def theta(x): return (1+2*sum(math.exp(-math.pi*n*n/(2*x)) for n in range(1, 30)))**2
TORI = ((4, 4, 4), (6, 4, 6), (8, 4, 8), (5, 8, 10), (6, 6, 12), (4, 3, 4), (6, 3, 6), (6, 4, 8), (6, 5, 10), (5, 4, 8), (5, 5, 10))
def band():
    bad = 0; print('torus, flux | zero-energy states, flux quanta | band gap, bound a(1-phi)/(1-phi) with a = 2 - theta | least and largest P(z,z)/phi (mean 1; constant on the infinite lattice and on tori that keep the translations)')
    for L1, L2, Nf in TORI:
        J, phi = hopping(L1, L2, Nf); w, v = np.linalg.eigh(J); z = int(np.sum(abs(w) < 1e-7)); d = np.sum(abs(v[:, :Nf])**2, 1)/phi; b = (2-theta(1-phi))/(1-phi)
        ok = np.abs(J-J.conj().T).max() < 1e-12 and z == Nf and w[0] > -1e-9 and w[Nf] >= b-1e-9 and abs(d.mean()-1) < 1e-9; bad += not ok
        print(L1, 'x', L2, '%.4f |' % phi, z, Nf, '| %.4f %.4f |' % (w[Nf], b), '%.5f %.5f' % (d.min(), d.max()), 'ok' if ok else 'FAIL')
    return bad
def projected():
    bad = 0; print('torus, flux, particles | zero-energy states | gap of H_proj/U | lower bound with 1/3, with 0.5347')
    THIN = [(8, 2, 4)]                                  # one side short: not covered, the gap may lie below the bounds for the infinite lattice
    for L1, L2, Nf in sorted(TORI, key=lambda t: (t[2]/(t[0]*t[1]), t[2]))+THIN:
        N = Nf//2; J, phi = hopping(L1, L2, Nf); v = np.linalg.eigh(J)[1][:, :Nf]; F = Fock(Nf); a = [F.ann(m, N) for m in range(Nf)]; b = [F.ann(m, N-1) for m in range(Nf)]
        M = sp.vstack([sum(v[j, m]*b[m] for m in range(Nf))@sum(v[j, m]*a[m] for m in range(Nf)) for j in range(L1*L2)]).tocsr(); dim = M.shape[1]
        if dim <= 2100: e = np.linalg.eigvalsh((.5*(M.conj().T@M)).toarray())[:8]
        else:
            Mh = M.conj().T.tocsr(); s = 6*phi; op = sla.LinearOperator((dim, dim), matvec=lambda x: s*x-.5*(Mh@(M@x)), dtype=complex)
            e = np.sort(s-sla.eigsh(op, k=5, which='LA', tol=1e-8, v0=np.ones(dim, complex), return_eigenvectors=False))
        g = e[e > 1e-6][0]; th = theta(phi); t = th/(2-th)-1; B = [phi/2*(2-theta(2*phi))*(D-t)/(th*(2-th)) for D in (1/3, .5347)]; z = int(np.sum(e < 1e-6)); thin = (L1, L2, Nf) in THIN; ok = z == 2 and (thin or g >= max(B)); bad += not ok
        print(L1, 'x', L2, '%.4f' % phi, N, '|', z, '| %.4f | %.4f %.4f' % (g, B[0], B[1]), ('thin torus, no bound claimed' if thin else 'ok') if ok else 'FAIL', flush=True)
    return bad
def chern():
    bad = 0; print('flux | lowest p of q levels: largest |energy|, next level | Chern number of the flat band')
    for p, q in ((1, 5), (1, 4), (1, 3), (2, 5), (3, 7), (4, 9)):
        phi = p/q; M = 20; ks = 2*np.pi*np.arange(M)/M; hop = []
        for a in range(q):                              # Landau gauge, period q in x and 1 in y
            for b in range(q):
                for m in range(-8, 9):
                    for d in range(-8, 9):
                        c = a-b-q*m
                        if abs(c) <= 8: hop.append((a, b, m, d, (-1)**((c+d+c*d) % 2)*math.exp(-np.pi/2*(1-phi)*(c*c+d*d))*np.exp(1j*np.pi*phi*(a+b+q*m)*d)))
        a, b, m, d = (np.array([h[i] for h in hop]) for i in range(4)); w = np.array([h[4] for h in hop]); V = {}; flat = 0; nxt = 9.
        for i, kx in enumerate(ks):
            for j, ky in enumerate(ks):
                H = np.zeros((q, q), complex); np.add.at(H, (a, b), w*np.exp(1j*(kx*m-ky*d))); e, v = np.linalg.eigh(H); V[i, j] = v[:, :p]; flat = max(flat, abs(e[:p]).max()); nxt = min(nxt, e[p])
        L = lambda x, y: (lambda z: z/abs(z))(np.linalg.det(V[x[0] % M, x[1] % M].conj().T@V[y[0] % M, y[1] % M]))
        C = sum(np.angle(L((i, j), (i+1, j))*L((i+1, j), (i+1, j+1))*L((i+1, j+1), (i, j+1))*L((i, j+1), (i, j))) for i in range(M) for j in range(M))/(2*np.pi)
        ok = flat < 1e-9 and abs(abs(C)-1) < 1e-6 and nxt >= (2-theta(1-phi))/(1-phi); bad += not ok; print('%d/%d |' % (p, q), '< 1e-9' if flat < 1e-9 else flat, '%.4f | %+.4f' % (nxt, C), 'ok' if ok else 'FAIL')
    return bad
def four():
    J, phi = hopping(6, 4, 8); S = 24; N = 4; bad = 0; th = theta(phi); t = th/(2-th)-1; g = phi/2*(2-theta(2*phi))*(.5347-t)/(th*(2-th)); rng = np.random.default_rng(3)
    band = (2-theta(1-phi))/(1-phi); s = (1+2/phi+(2+4*phi)/g+(1-phi)/g/2)/band; print('model | zero-energy states | gap/t | lower bound of Theorem 1.4 with 0.5347')
    for hard in (False, True):
        B = list(itertools.combinations(range(S), N) if hard else itertools.combinations_with_replacement(range(S), N)); I = {b: i for i, b in enumerate(B)}; r = []; c = []; x = []
        for j, b in enumerate(B):
            if not hard: r.append(j); c.append(j); x.append(complex(sum(math.comb(b.count(z), 2) for z in set(b))))      # U = t = 1
            for z in set(b):
                nz = b.count(z); rest = list(b); rest.remove(z)
                for y in range(S):
                    if hard and y in rest: continue
                    r.append(I[tuple(sorted(rest+[y]))]); c.append(j); x.append(J[y, z]*math.sqrt(nz*(rest.count(y)+1)))
        H = sp.csr_matrix((x, (r, c)), shape=(len(B),)*2); top = float(abs(H).sum(1).max()); v0 = rng.normal(size=len(B))+1j*rng.normal(size=len(B))
        e = np.sort(sla.eigsh(H, k=6, which='SA', tol=1e-8, v0=v0, ncv=60, maxiter=4000, return_eigenvectors=False)); z = int(np.sum(e < 1e-6)); gp = e[e > 1e-6][0]; b = 1/s if hard else 1/(1/g+s); ok = z == 2 and gp >= b; bad += not ok
        print('hard core' if hard else 'U = t    ', '|', z, '| %.4f | %.4f' % (gp, b), 'ok' if ok else 'FAIL', flush=True)
    return bad
f = {'models': models, 'band': band, 'projected': projected, 'chern': chern, 'four': four}[sys.argv[1]](); print('RESULT', sys.argv[1], 'OK' if not f else 'FAIL'); sys.exit(bool(f))
