# The bounds for the density response, the order field and the weighted bound (sections 5, 6, 8) on tori 4x2x1 and 4x2x2. t = 1, floating point.
# Only the sectors with M/2-1, M/2, M/2+1 bosons are built; every formula is written so that no other sector is needed.
import numpy as np, itertools, math, resource, os, sys
import scipy.sparse as sp, scipy.sparse.linalg as sl
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kernel import kernel
from common import check, finish
peak = lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == "darwin" else 1e3)
def run(S, mu, rs, pi_, N=None):
    V = kernel(S, mu); x = np.array(list(itertools.product(*[range(s) for s in S]))); M = len(x); ix = {tuple(z): i for i, z in enumerate(x)}; K = np.array([[V(a-b) for b in x] for a in x])
    p = 2*np.pi*np.array(pi_)/np.array(S); ph = np.exp(-1j*x@p); dirs = [j for j in range(3) if S[j] > 1]; nb = [(i, ix[tuple((z+np.eye(3, dtype=int)[j]) % S)], j) for i, z in enumerate(x) for j in dirs]
    sec, rho, hop, hall = {}, {}, {}, {}; half = N is None; N = M//2 if half else N
    for n in (N-1, N, N+1):
        st = np.array([sum(1 << i for i in c) for c in itertools.combinations(range(M), n)], dtype=np.int64); st.sort(); sec[n] = st; oc = ((st[:, None] >> np.arange(M)) & 1).astype(np.int8); rho[n] = (N/M-oc).astype(np.float32)
        def move(pairs):
            R, C = [], []
            for i, j in pairs: k = np.nonzero(oc[:, i] != oc[:, j])[0]; C.append(k); R.append(np.searchsorted(st, st[k] ^ (1 << i) ^ (1 << j)))
            R, C = np.concatenate(R), np.concatenate(C); return sp.csr_matrix((np.ones(len(R)), (R, C)), shape=(len(st),)*2)
        hop[n] = -move([(i, j) for i, j, _ in nb]); hall[n] = (move(list(itertools.combinations(range(M), 2)))+n*sp.identity(len(st)))/M**2      # second one: B_0* B_0 / M^2
    def low(i, n): k = np.nonzero((sec[n] >> i) & 1)[0]; return sp.csr_matrix((np.ones(len(k)), (np.searchsorted(sec[n-1], sec[n][k] ^ (1 << i)), k)), shape=(len(sec[n-1]), len(sec[n])))
    dn = [low(i, N) for i in range(M)]; up = [low(i, N+1).T.tocsr() for i in range(M)]                       # b_i and b_i* on the sector N
    Q0 = np.array([np.pi if s > 1 else 0 for s in S]); vf = lambda q: float((K[0]*np.cos((x-x[0])@q)).sum()); al = -vf(Q0); ej = np.array([2-2*np.cos(p[j]) for j in range(3)]); Ep = ej[dirs].sum()
    print("torus", S, "mu", mu, "p/2pi", pi_, "v(p) %.4f, v(pi,pi,pi) %.4f, c %.3f" % (vf(p), vf(Q0), 4*np.pi/mu**2/M))
    for r in rs:
        H = {n: (hop[n]+sp.diags(r*.5*np.einsum('ni,ij,nj->n', rho[n], K, rho[n]))).tocsr() for n in sec}; w = {n: sl.eigsh(H[n], k=1, which='SA', tol=1e-12) for n in sec}; E = w[N][0][0]; Psi = np.abs(w[N][1][:, 0]); ne = all(w[n][0][0] > E-1e-9 for n in sec)
        inv = lambda b, n: sum(b_@sl.minres(H[n]-E*sp.identity(len(b_)), b_, rtol=1e-11, maxiter=5000)[0] for b_ in (b.real.copy(), b.imag.copy()) if np.linalg.norm(b_) > 1e-12)
        rp = Psi*(rho[N]@ph); chi = 2/M*inv(rp, N); f = 2/M*np.vdot(rp, H[N]@rp-E*rp).real; Sp = np.vdot(rp, rp).real/M; b0 = [d@Psi for d in dn]; bd = [u@Psi for u in up]
        g = np.array([[(b0[i]@b0[j]+bd[i]@bd[j])/4 for j in range(M)] for i in range(M)]); g3 = (rho[N]*(Psi**2)[:, None]).T@rho[N]; Gj = [np.mean([g[i, k] for i, k, j in nb if j == d]) for d in dirs]; GE = sum(G*ej[d] for G, d in zip(Gj, dirs))
        X = [sum(ph[i]*b0[i] for i in range(M))/2, sum(ph[i]*bd[i] for i in range(M))/2]; gp = sum(np.vdot(a, a).real for a in X)/M; C2 = 2/M*sum(np.vdot(a, H[n]@a-E*a).real for a, n in zip(X, (N-1, N+1)))
        C = sum(4*g[i, k]-2*np.cos((x[i]-x[k])@p)*(g3[i, k]+g3[k, i]) for i, k, j in nb)/M+r*sum(K[i, j]*(np.cos((x[i]-x[j])@p)*g[i, j]-g3[i, j]) for i in range(M) for j in range(M))/M
        ir = 4*Ep*sum(inv(a, n) for a, n in zip(X, (N-1, N+1)))/M; Yh = Psi@(hall[N]@Psi); bd_ = 1/(r*(vf(p)+al))
        co = np.cos(x@p)*np.sqrt(2/M); app = lambda z: (sum(co[i]*(dn[i]@z) for i in range(M))/2, sum(co[i]*(up[i]@z) for i in range(M))/2); F = lambda z, n: (lambda u: hall[n]@u-.1*u)(hall[n]@z-.1*z)      # F = (Y - 1/10)^2
        xP = app(Psi); cm = [H[n]@a-E*a for a, n in zip(xP, (N-1, N+1))]; FP = F(Psi, N); xF = app(FP); hF = app(H[N]@FP); CF = sum(a@b for a, b in zip(xF, cm))+sum((H[n]@a-c)@b for a, b, c, n in zip(xF, xP, hF, (N-1, N+1)))
        D2 = 2*sum(a@F(b, n) for a, b, n in zip(xP, cm, (N-1, N+1))); fx = sum(a@b for a, b in zip(xF, xP)); wF = Psi@FP
        # trial operator T = (B_0* B_p - B_-p* B_0)/M
        bp = sum(ph[i]*b0[i] for i in range(M)); bz = sum(b0); TP = (sum(d.T@bp for d in dn)-sum(ph[i]*(dn[i].T@bz) for i in range(M)))/M; num = np.vdot(TP, rp).real; den = np.vdot(TP, H[N]@TP-E*TP).real; want = (bz@bz-np.vdot(bp, bp).real)/M
        ok = [chi <= bd_*(1+1e-9) if r > 0 else None, ir <= 1, gp**2*8*Ep <= C, abs(f-4*GE) < 1e-7, abs(C-C2) < 1e-7*(1+abs(r)), abs(abs(num)-want) < 1e-7, 2/M*num**2/den <= chi+1e-9]
        print("  r %7.2f: %s | neutral state lowest %s | chi/bound %.3f, r v chi %.4f, S/bound %.3f | g 4E-form %.3f, g^2 8E/C %.3f | Y %.4f | weighted: <FX'^2>^2 8E/(w C^F) %.3f, rest R/C^F %.2f" % (r, "%d of 7 relations hold" % sum(o in (True, None) for o in ok)+("" if half else " (the formula for C_p is meant for density 1/2 only)"), ne, chi/bd_, r*vf(p)*chi, Sp/np.sqrt(GE/(r*(vf(p)+al))) if r > 0 else 0, ir, gp**2*8*Ep/C, Yh, fx**2*8*Ep/(wF*CF), D2/CF-1))
        name = "torus %s, r = %g, p/2pi = %s" % (S, r, pi_)
        if half and r > 0: check("seven relations and neutral ground state, "+name, all(ok) and ne)
        elif half: check("neutral ground state with attraction, "+name, not ne, True)
        else: print("    NOTE density %d/%d, nothing proved there: chi below the bound %s, infrared bound %s, lowest state has Q = 0 %s" % (N, M, chi <= bd_, ir <= 1, ne))
        if peak() > 280: sys.exit("more than 280 MB, stopped")
run((4, 2, 1), .8, (.5, 2., 7., 60., 1000.), (1, 0, 0)); run((4, 2, 2), .8, (.5, 2., 7., 60., 1000.), (1, 0, 0)); run((4, 2, 2), .8, (1., 2.07), (1, 1, 0)); run((4, 2, 1), .8, (-1.,), (1, 0, 0))
run((4, 2, 2), .8, (.5, 2.07), (1, 0, 0), 7)
finish()
