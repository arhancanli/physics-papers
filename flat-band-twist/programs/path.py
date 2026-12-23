# The inequalities along a path (Lemma 3.3) and between two paths (Lemma 3.4), for ground states and random states of small rings, every start,
# every end at distance >= 2 cells, both ways round.  Phases are read off from the overlaps.  usage: path.py MODEL L [control]
# control: the seam carries the phase of one electron instead of a pair.
import sys
from holes import *
from numpy.linalg import norm
name, L, wrong = sys.argv[1], int(sys.argv[2]), 'control' in sys.argv; ker = kernel(name); s = ker[1]; rng = np.random.default_rng(5); bad = 0; tests = 0; most = 0; cond = 0
def lower(M, n):                           # a_m on bit strings, n -> n-1 particles
    S = [b for b in range(1 << M) if bin(b).count('1') == n]; R = {b: q for q, b in enumerate(b for b in range(1 << M) if bin(b).count('1') == n-1)}; A = np.zeros((M, len(R), len(S)))
    for q, b in enumerate(S):
        for m in range(M):
            if b >> m & 1: A[m, R[b ^ 1 << m], q] = (-1)**bin(b & ((1 << m)-1)).count('1')
    return A
for t in ([np.pi] if wrong else [.3, 1., 1.4, np.pi]):
    Qp, Qm = twisted(ker, L, [t]), twisted(ker, L, [-t]); (U, _), (V, _) = site_modes(Qp), site_modes(Qm); M = L; eps = 1/s
    for n in range(1, M):
        A, H = occupation(U, n), occupation(V, M-n).transpose(0, 2, 1); a, b = A.shape[1], H.shape[1]; X = np.einsum('xac,bd->xabcd', A, np.eye(b)) + np.einsum('ac,xdb->xabcd', np.eye(a), H)
        X = X.reshape(-1, a*b, a*b) - np.eye(a*b); g0 = np.linalg.eigh(np.einsum('xpq,xqr->pr', X, X))[1][:, 0]; al = np.einsum('xm,mpa->xpa', U.conj(), lower(M, n)); et = np.einsum('xm,mqb->xbq', V.conj(), lower(M, M-n))
        for psi in [g0] + [rng.normal(size=a*b) + 1j*rng.normal(size=a*b) for _ in range(2)]:
            psi = psi/norm(psi); E = norm(X@psi, axis=1)**2; W = np.einsum('xpa,ab,ybq->xypq', al, psi.reshape(a, b), et, optimize=True)      # a(u_x) h(v_y) psi
            for x in range(s*L):
                for D in range(2, L-1):
                    ends = []
                    for sg, steps in ((1, D), (-1, L-D)):
                        z, f, tot = x, 1., 0.
                        for k in range(steps):
                            y = s*((z//s + sg) % L) + z % s; r = Qp[z, y]/Qm[z, y]; r /= abs(r)
                            if wrong and abs(z//s - y//s) > 1: r = r*np.exp(1j*t*np.sign(y//s - z//s))
                            c = abs(Qp[z, y])/eps; z, z0, f = y, z, f*r; tot += (4*np.sqrt(1-c*c) + 2*np.sqrt(2-2*c))/np.sqrt(min(1-c, 2*c*c))*np.sqrt(E[z0]+E[z])
                            if not wrong: cond = max(cond, abs(Qp[x, z]-f*Qm[x, z]))
                            d = norm(np.conj(f)*W[x, z] + W[z, x]); tests += 1; bad += d > tot + 1e-7; most = max(most, d/tot) if tot > 1e-5 else most
                        ends.append((d, f))
                    (d1, f1), (d2, f2) = ends; tests += 1; bad += abs(f1-f2)*norm(W[x, z]) > d1 + d2 + 1e-9; bad += (not wrong) and abs(abs(f1-f2)-2*abs(np.sin(t))) > 1e-9
if wrong: print(f'REFUSED: {bad} of {tests} inequalities violated' if bad else 'accepted'); sys.exit(1)
ok = bad == 0 and cond < 1e-10; print(f'RESULT path {name} L={L}: {tests} inequalities, violations {bad}, condition (3.4) holds: {cond < 1e-10}, largest left side / right side {most:.3f}'); sys.exit(int(not ok))
