"""Static energy of the electron-hole pair in lattice balls of polarizable atoms, compared with the dielectric sphere (Figure 1).
For every atom x of the ball the linear system M_Lambda p = g_x is solved by conjugate gradients (products with M_Lambda by FFT), one x for each
orbit of the 48 symmetries. With phi = ground state of the hard-wall lattice Laplacian, S = instantaneous polarization energy (Section 4) and V(0) = 2 the program prints
      Y(R) = R1 ( -<V> - <S> + 2 s_inf )       in the state phi x phi,       R1 = pi/(lowest eigenvalue of the Laplacian)^(1/2),
which Section 5 predicts to tend to  -J/eps + kappa(eps).   usage: static_balls.py EPS R [R ...]"""
import sys, math
import numpy as np
from scipy.fft import rfftn, irfftn
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh
sys.path.insert(0, __file__.rsplit('/', 1)[0] if '/' in __file__ else '.')
from constants import one_particle, chi_of

EPS = float(sys.argv[1]); CHI = chi_of(EPS); V0 = 2.
t = (np.arange(20000) + .5)/20000; dens = 2*np.sin(np.pi*t)**2
Si = lambda a: float(np.mean(np.sinc((np.arange(200000) + .5)/200000*a/np.pi))*a)
JB = 2 - Si(2*np.pi)/np.pi + Si(4*np.pi)/(2*np.pi)
KAP = sum((EPS - 1)*(l + 1)/(EPS*(EPS*l + l + 1))*float(np.mean(dens*t**(2*l))) for l in range(1, 400))
SINF = one_particle(CHI, 1., 1.)[1]


def ball(R):
    m = int(math.ceil(R)) - 1; n = 2*m + 1; nf = 4*m + 2
    g = np.arange(-m, m + 1); P = np.stack(np.meshgrid(g, g, g, indexing='ij'), -1); mask = (P**2).sum(-1) < R*R
    f = np.fft.fftfreq(nf, 1./nf); Y = np.stack(np.meshgrid(f, f, f, indexing='ij'), -1); r2 = (Y**2).sum(-1); r2[0, 0, 0] = 1.
    K = {}
    for i in range(3):
        for j in range(i, 3):
            a = ((i == j) - 3*Y[..., i]*Y[..., j]/r2)/r2**1.5; a[0, 0, 0] = 0.; K[i, j] = rfftn(a).real      # even kernel, real transform
    v = r2**-.5; v[0, 0, 0] = V0
    return P[mask].astype(float), mask, (n, nf), K, rfftn(v).real


def conv(kernel, field, mask, n, nf):
    a = np.zeros((n, n, n)); a[mask] = field
    return irfftn(kernel*rfftn(a, s=(nf,)*3), s=(nf,)*3)[:n, :n, :n][mask]


def apply_M(p, mask, n, nf, K):
    a = np.zeros((3, n, n, n)); a[:, mask] = p
    h = rfftn(a, s=(nf,)*3, axes=(1, 2, 3))
    s = np.stack([sum(K[min(i, j), max(i, j)]*h[j] for j in range(3)) for i in range(3)])
    return irfftn(s, s=(nf,)*3, axes=(1, 2, 3))[:, :n, :n, :n][:, mask] + p/CHI


def solve(b, *A):
    x = b*CHI; r = b - apply_M(x, *A); p = r.copy(); rr = (r*r).sum(); stop = 1e-16*(b*b).sum()
    while rr > stop:
        q = apply_M(p, *A); a = rr/(p*q).sum(); x += a*p; r -= a*q; new = (r*r).sum(); p = r + new/rr*p; rr = new
    return x


def field(P, x):
    d = P - x; r = np.linalg.norm(d, axis=1); r[r == 0] = np.inf
    return (d/r[:, None]**3).T


print('eps %g  chi %.6f  s_inf %.5f  J %.6f  kappa %.5f   predicted limit -J/eps + kappa = %.4f   without image charges -J/eps = %.4f'
      % (EPS, CHI, SINF, JB, KAP, KAP - JB/EPS, -JB/EPS))
Ys = []
for R in [float(a) for a in sys.argv[2:]]:
    P, mask, (n, nf), K, Vh = ball(R); A = (mask, n, nf, K); N = len(P)
    idx = -np.ones(mask.shape, int); idx[mask] = np.arange(N); rows, cols = [], []
    for ax in range(3):
        a = np.moveaxis(idx, ax, 0); ok = (a[1:] >= 0) & (a[:-1] >= 0); rows.append(a[1:][ok]); cols.append(a[:-1][ok])
    i, j = np.concatenate(rows), np.concatenate(cols)
    adj = coo_matrix((np.ones(2*len(i)), (np.r_[i, j], np.r_[j, i])), shape=(N, N)).tocsr()
    e, f = eigsh(adj, k=1, which='LA', tol=1e-12); phi2 = f[:, 0]**2; T0 = 6 - e[0]; R1 = math.pi/math.sqrt(T0)
    key = np.sort(np.abs(P), axis=1); reps, inv = np.unique(key, axis=0, return_inverse=True); inv = inv.ravel()
    self_e = np.empty(len(reps))
    for a, x in enumerate(reps):
        b = field(P, x); self_e[a] = .5*(b*solve(b, *A)).sum()
    mean = np.zeros((3, N))                                     # mean field of the density phi^2: sum_x phi(x)^2 g_x
    for ax in range(3):
        q = np.fft.fftfreq(nf, 1./nf); Y = np.stack(np.meshgrid(q, q, q, indexing='ij'), -1); r2 = (Y**2).sum(-1); r2[0, 0, 0] = 1.
        c = np.zeros((n, n, n)); c[mask] = phi2
        mean[ax] = irfftn(rfftn(Y[..., ax]/r2**1.5)*rfftn(c, s=(nf,)*3), s=(nf,)*3)[:n, :n, :n][mask]
    # the kernel is odd; the entry at distance nf/2 is never used, because all distances are at most 2m < nf/2
    cross = float((mean*solve(mean, *A)).sum()); vv = float(phi2@conv(Vh, phi2, mask, n, nf)); se = float(phi2@self_e[inv])
    y = R1*(-vv - (2*se - cross) + 2*SINF); Ys.append((R1, y))
    print('R %-5g atoms %-6d orbits %-4d R1 %.4f   R1<V> %.4f   R1*cross %.4f   2R1(s_inf-self) %.4f   Y %.4f'
          % (R, N, len(reps), R1, R1*vv, R1*cross, 2*R1*(SINF - se), y), flush=True)
A_ = np.array([[1, 1/a] for a, _ in Ys[-3:]]); c = np.linalg.lstsq(A_, np.array([b for _, b in Ys[-3:]]), rcond=None)[0]
print('straight line in 1/R1 through the last %d points: limit %.4f, slope %.3f; predicted %.4f' % (min(3, len(Ys)), c[0], c[1], KAP - JB/EPS))
# passed (at least three balls): the difference to the prediction decreases with R, and the limit of the straight line differs from it by less than half of the image
# term kappa. So the run fails if the image charges are left out or counted twice. The theorem gives no explicit bound for a ball of finite size.
gap = [abs(y - (KAP - JB/EPS)) for _, y in Ys]
good = len(gap) > 2 and all(b < a for a, b in zip(gap, gap[1:])) and abs(c[0] - (KAP - JB/EPS)) < KAP/2
print('RESULT PASSED' if good else 'RESULT FAILED')
