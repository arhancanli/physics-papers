"""The constants J, kappa, c_2, and the exact coefficient e_2(R) of lambda^2 in E - E_2b for true lattice balls (Section 10), Model A up to 17,071 atoms,
Model B up to R = 7, with the constant c_2^B - c_2 of Section 9.5; and the sum <u> of Section 7 over lattice balls with the continuum density.   usage: large_balls.py"""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from scipy.special import sici
from scipy.fft import rfftn, irfftn
pi = np.pi; te, th, omega, d = 1.0, 0.5, 20.0, 1.0; alpha = 2*d*d/omega
J = 2 - sici(2*pi)[0]/pi + sici(4*pi)[0]/(2*pi)
t, w = np.polynomial.legendre.leggauss(600); s = (t + 1)/2; w = w/2
kappa = np.sum(w*np.sin(pi*s)**2*(s*s/(1 - s*s) + np.arctanh(s)/s - 1))
print(f"J {J:.9f}  kappa {kappa:.9f}  J+kappa {J+kappa:.6f}")

def ball(R):
    m = int(np.ceil(R)); g = np.arange(-m, m + 1); X = np.array(np.meshgrid(g, g, g, indexing="ij")).reshape(3, -1).T; X = X[(X**2).sum(1) < R*R - 1e-9]
    index = -np.ones((2*m + 3,)*3, int); index[tuple((X + m + 1).T)] = np.arange(len(X)); I, Q = [], []
    for e in np.eye(3, dtype=int):
        j = index[tuple((X + m + 1 + e).T)]; i = np.nonzero(j >= 0)[0]; I += [i, j[i]]; Q += [j[i], i]
    I, Q = np.concatenate(I), np.concatenate(Q)
    return X, sp.csr_matrix((np.full(len(I), -1.0), (I, Q)), shape=(len(X),)*2)          # sum of hops, without the diagonal 6

def resolvent(hop, shift, tt, b):                                                          # (omega + tt(6 + hop - shift))^-1 b by its Neumann series
    c = omega + tt*(6 - shift); x = b/c; term = x
    while np.abs(term).max() > 1e-15*np.abs(x).max(): term = -tt*(hop@term)/c; x = x + term
    return x

def field(X, y):
    r = y - X; q = (r**2).sum(1).astype(float); return d*np.where(q[:, None] > 0, r/np.where(q > 0, q, 1)[:, None]**1.5, 0)

def orbit(y):                                                                              # number of images under the 48 symmetries of the cube
    return len({tuple(np.array(sg)*y[list(p)]) for p in ((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)) for sg in np.array(np.meshgrid(*[[1,-1]]*3)).reshape(3, -1).T})

c2 = 0.0
for tt in (te, th):                                                                        # infinite lattice: cut at |r| < 16 plus the tail of omega^-1 |G|^2
    X, hop = ball(19.0); g = field(X, np.zeros(3, int)); inside = (X**2).sum(1) < 16.0**2 - 1e-9; g = g*inside[:, None]
    c2 -= (g*resolvent(hop, 0.0, tt, g)).sum() + d*d*4*pi/(omega*(3*inside.sum()/(4*pi))**(1/3))
print(f"c_2 {c2:.5f} (cut-off 16)")

rows = []
for R in (4.0, 5.0, 6.0, 7.0, 8.0, 10.0, 12.0, 14.0, 16.0):
    X, hop = ball(R); n = len(X); e1, phi = sl.eigsh(-hop, k=1, which="LA", tol=1e-12); e1 = 6 - e1[0]; phi = np.abs(phi[:, 0]); e2 = 0.0; count = 0
    for i, y in enumerate(X):
        if not y[0] >= y[1] >= y[2] >= 0: continue
        m = orbit(y); count += m; b = field(X, y)*phi[:, None]; mean = phi@b
        e2 -= m*((b*resolvent(hop, e1, te, b)).sum() + (b*resolvent(hop, e1, th, b)).sum() - 2*(mean@mean)/omega)
    assert count == n; rows.append((R, e2)); ratio = R*(e2 - c2)/(4*pi*alpha)
    print(f"Model A R {R:4.1f} atoms {n:5d} R^2 e_1/pi^2 {R*R*e1/pi**2:.4f} e_2 {e2:.6f} R(e_2-c_2)/(4 pi alpha) {ratio:.4f}", flush=True)
N = 48; k = 2*pi*np.fft.fftfreq(N); e = np.add.outer(np.add.outer(2 - 2*np.cos(k), 2 - 2*np.cos(k)), 2 - 2*np.cos(k))
Q = np.fft.ifftn(1/(2*omega + th*e)).real; h = np.fft.fftfreq(N, 1/N); r2 = np.add.outer(np.add.outer(h*h, h*h), h*h); r2[0, 0, 0] = np.inf
cb = 1.5*d**4/omega**2*((r2**-3.0*(r2 < 22**2)/(Q[0, 0, 0] + Q)).sum() + 4*pi/(3*22.0**3)/Q[0, 0, 0]); print(f"c_2^B - c_2 {cb:.4f}")
rows = np.array(rows); diff = []
for R, e2A in rows[:4]:                                                                    # Model B, blocked resolvents by Schur complements
    X, hop = ball(R); n = len(X); e, U = np.linalg.eigh(6*np.eye(n) + hop.toarray()); e = e - e[0]; phi = np.abs(U[:, 0]); e2 = 0.0
    ah, ae = omega + th*e, omega + te*e; Qn = (U**2)@(1/(ae[:, None] + th*e[None])).T; Q2 = (U/(2*omega + th*e))@U.T; dg = np.diag(Q2)
    for y in range(n):
        if not X[y][0] >= X[y][1] >= X[y][2] >= 0: continue
        b = field(X, X[y])*phi[:, None]; mean = phi@b; c = U.T@b; sq = (c*c).sum(1); Qy = U[y]/ah; Qyy = Qy@U[y]; Qb = Qy@c
        one = (sq/ah).sum() - Qb@Qb/Qyy - 2*((mean@mean) - phi[y]*(Qb@mean)/Qyy)/omega + (sq*(1 - phi[y]**2/(Qn[y]*ae))/ae).sum()
        o = np.arange(n) != y; r6 = ((X[o] - X[y])**2).sum(1).astype(float)**3; q = Q2[y, o]
        lost = (phi[y]**2*dg[o] + phi[o]**2*dg[y] - 2*phi[y]*phi[o]*q)/(dg[y]*dg[o] - q*q)/(2*omega)**2
        e2 += orbit(X[y])*(-one + 0.5*(6*d**4/r6*lost).sum())
    diff.append(e2 - e2A); print(f"Model B R {R:4.1f} atoms {n:5d} e_2 {e2:.6f} difference to Model A {e2 - e2A:.5f}", flush=True)

for R in (6, 10, 14, 20):                                                                  # <u>, continuum density restricted to the lattice, convolution by FFT
    M = 4*R; k = np.fft.fftfreq(M, 1/M); K = np.meshgrid(k, k, k, indexing="ij"); r = np.sqrt(sum(a*a for a in K)); ins = r < R; r[0, 0, 0] = 1
    p = np.where(ins, (np.sin(pi*r/R)/r)**2, 0); p[0, 0, 0] = (pi/R)**2; p /= p.sum(); F = rfftn(p)
    def conv(a): a[0, 0, 0] = 0; return irfftn(F*rfftn(a), s=(M,)*3)
    own = (conv(r**-4.0)[ins]).sum(); mixed = sum((conv(a/r**3)[ins]**2).sum() for a in K); h = np.arange(-40, 41); q = np.add.outer(np.add.outer(h*h, h*h), h*h)*1.0; q[40, 40, 40] = np.inf
    v = (np.arange(400) + .5)/200 - 1; g4 = (q**-2.0).sum() + 24*np.mean(1/(1 + np.add.outer(v*v, v*v))**2)/40.5; del q
    print(f"static sum R {R:3d}  R<u>/(4 pi) {R*(g4 - own + mixed)/(4*pi):.4f}", flush=True); last = R*(g4 - own + mixed)/(4*pi)
ok = abs(ratio - J - kappa) < 0.03 and abs(last - J - kappa) < 0.01 and all(0 < cb - x < 2/R**2 for x, R in zip(diff, rows[:4, 0]))
print("RESULT", "PASSED" if ok else "FAILED")
