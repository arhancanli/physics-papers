# Second program for Section 5, written separately from a1_flux.py, with a C-infinity step, the transversal projection P and the soft cut tau.
# (a) kernel identity behind (5.2);  (b) lower bound (5.3);  (c) weighted norms of (5.4);  (d) the exponents of Section 6 in exact fractions.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check()
from fractions import Fraction as Fr
import numpy as np
bad = []
def e(s): s = np.asarray(s, float); r = np.zeros_like(s); p = s > 1e-9; r[p] = np.exp(-1/s[p]); return r
def step(s): return e(s)/(e(s)+e(1-np.asarray(s, float)))
gs = np.linspace(1, 2, 8001); h = gs[1]-gs[0]; V = step(gs-1); V1 = np.gradient(V, h); Ze = gs*V1
def ft(f, q): q = np.atleast_1d(q); return np.array([(np.exp(-1j*z*gs)*f).sum()*h for z in q])
rng = np.random.default_rng(5); worst = 0
for _ in range(300):
    k, kp = rng.uniform(-6, 6, 2); pe = rng.uniform(0, 4); r = rng.uniform(0, 1); mu = r/2; K, Kp = np.hypot(k, pe), np.hypot(kp, pe); q = k-kp
    a1, zq, sq = ft(V1, q)[0], ft(Ze, q)[0], ft(V1*gs**2, q)[0]; S = 1/(K+Kp)
    lhs = (K-Kp)/q*(k+kp)/2*a1-r*zq*(k+kp)/2
    rhs = S*(2*k*kp*a1-2*mu*(k*Kp+K*kp)*zq+2*mu*mu*K*Kp*sq)+S*0.5*q*q*a1-2*mu*mu*K*Kp*sq*S-r*0.5*q*(K-Kp)*S*zq
    worst = max(worst, abs(lhs-rhs)/(1+abs(lhs)))
print('(a) identity (5.2) at 300 random points, largest relative residual %.1e' % worst); bad += [worst > 1e-10]
def Pm(k, pe, w):
    n = len(k); P = np.zeros((2*n, 2*n)); i = np.arange(n); P[i, i] = 1-k*k/w**2; P[i+n, i+n] = 1-pe*pe/w**2; P[i, i+n] = P[i+n, i] = -k*pe/w**2; return P
print('(b) (5.3) with rho = 1: -(smallest eigenvalue)/(rho_dot^2+sigma^-2) must stay bounded; columns rho_dot = 0, 0.05, 0.3, 1')
for L in (1, 2, 4, 8):
    row = []
    for r in (0.0, 0.05, 0.3, 1.0):
        lo = 0
        for pe in (0.02, 0.5, 1.5, 4., 12.):
            Km = 22+2*L; n = 361; k = np.linspace(-Km, Km, n); dk = k[1]-k[0]; w = np.maximum(np.hypot(k, pe), 1e-9)
            q = np.arange(-(n-1), n)*dk; A1, Z = ft(V1, q), ft(Ze, q); I = np.arange(n)[:, None]-np.arange(n)[None, :]+n-1; kk = k[:, None]+k[None, :]
            M = (kk*kk/(2*(w[:, None]+w[None, :]))*A1[I]-r*kk/2*Z[I])*dk/(2*np.pi); t = step(w/L-1)/np.sqrt(w); M = t[:, None]*M*t[None, :]
            P = Pm(k, pe, w); MM = P@np.kron(np.eye(2), M)@P; lo = min(lo, np.linalg.eigvalsh((MM+MM.conj().T)/2)[0])
        row.append(-lo/(r*r+L**-2.))
    print('    sigma = %d: ' % L+'  '.join('%.3f' % v for v in row)); bad += [max(row) > 1.5]
V2, Z1 = np.gradient(V1, h), np.gradient(Ze, h); lim = (1, V1.max(), abs(V*V2-V1**2).max(), abs(V*Z1-V1*Ze).max())
print('(c) (5.4) with rho = 1: weighted norms of b, [b,|k|], [b,[|k|,b]], [b, zeta part]; suprema of the classical symbols %.2f %.2f %.2f %.2f' % lim)
for Km, Ls in ((16, (1, 2, 4, 8)), (32, (1, 2, 4, 8)), (64, (2, 8))):
    for L in Ls:
        out = np.zeros(4)
        for pe in (0.02, 1.5, 6.):
            dk = 0.25; n = int(2*Km/dk); j = np.arange(n)-n//2; k = j*dk; y = j*(2*np.pi/(n*dk))
            vs = step(y-1)*(1-step((y-4)/7)); ze = np.where(y < 3, y*np.gradient(step(y-1), y), 0); U = np.exp(-1j*np.outer(k, y))/np.sqrt(n)
            a, z = (U*vs)@U.conj().T, (U*ze)@U.conj().T; w = np.maximum(np.hypot(k, pe), 1e-9)
            th = step(w/L-1)*(1-step((np.abs(k)-0.6*Km)/(0.3*Km)))            # smooth end of the momentum window
            P = Pm(k, pe, w); s = (k[:, None]+k[None, :])/2; t2, w2 = np.r_[th, th], np.r_[w, w]
            b, bz = (P@(t2[:, None]*np.kron(np.eye(2), s*m)*t2[None, :])@P for m in (a, z)); iw = np.where(t2 > 0, 1/np.sqrt(w2), 0.)
            nrm = lambda X: np.linalg.norm(iw[:, None]*X*iw[None, :], 2); c1 = b*w2[None, :]-w2[:, None]*b
            out = np.maximum(out, [nrm(b), nrm(c1), nrm(b@c1-c1@b), nrm(b@bz-bz@b)])
        print('    window %d, sigma = %d: ' % (Km, L)+' '.join('%.3f' % v for v in out), flush=True); bad += [any(o > 1.02*l for o, l in zip(out, lim))]
c, gm, ep = Fr(7, 5), Fr(9, 10), Fr(4, 5)          # T_0 = alpha^-c, rho = alpha t^gm, sigma = T^-ep/alpha
chk = {'moving plane': gm-2+1, 'plane and soft cut': -gm-2*(gm-ep)+1, 'force': Fr(-1), 'coupling (times alpha)': -Fr(3, 2)*ep+1, '[M,A]': -2*gm+1, 'energy cut-off': 1-2*gm-1, 'change of sigma (times alpha)': (-3*ep+2)/2}
print('(d) exponents of T_n in the losses per interval: '+', '.join('%s %s' % (a, b) for a, b in chk.items()))
print('    g T_0 = alpha^%s, sigma_0 = alpha^%s, sigma_n rho >= T_n^%s' % (Fr(3, 2)-c, c*ep-1, gm-ep)); bad += [any(v >= 0 for v in chk.values()), Fr(3, 2)-c <= 0, c*ep-1 <= 0]
print('RESULT b1 %s   memory %.0f MB' % ('FAILED' if any(bad) else 'PASSED', guard.mem())); sys.exit(any(bad))
