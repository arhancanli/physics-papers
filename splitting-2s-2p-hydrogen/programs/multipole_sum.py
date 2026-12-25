# Second-order energy difference E_2s - E_2p (floating point) with the full factor exp(ikx), recoil (p-k)^2/2 and the Coulomb potential in the
# intermediate state; photons alpha^2 <= k <= Lam = 1. B-splines, partial waves coupled by k.p. Atomic units for the atom, mc^2 for the result.
import numpy as np
from scipy.interpolate import BSpline
from numpy.polynomial.legendre import leggauss
import sturm as st
ordk, NI, LM, rmax, q = 9, 110, 5, 70., 1.10
br = np.concatenate([[0], np.cumsum(q**np.arange(NI))]); br *= rmax/br[-1]
kn = np.concatenate([[0]*(ordk-1), br, [rmax]*(ordk-1)]); nb = len(kn)-ordk
t, g = leggauss(ordk+6); x = np.concatenate([(b-a)/2*t+(a+b)/2 for a, b in zip(br[:-1], br[1:])]); w = np.concatenate([(b-a)/2*g for a, b in zip(br[:-1], br[1:])])
spl = BSpline(kn, np.eye(nb), ordk-1); B = spl(x).T[1:-1]; dB = spl.derivative()(x).T[1:-1]; n = len(B)
ip = lambda a, b: (a*w)@b.T
S0 = ip(B, B); T = .5*ip(dB, dB); V1 = ip(B/x, B); V2 = ip(B/x**2, B); DD = ip(B, dB)
e = np.exp(-x/2); Rp = (-2+x/2)*e/(2*np.sqrt(2)); A = e/(2*np.sqrt(6)); Bb = -(x/2)*e/(2*np.sqrt(6)); r3 = np.sqrt(3)
src = lambda f: (B*w)@(x*f)
chans = [("2s", 1, 1., {1: Rp/r3}), ("2p", 0, 1/3, {0: r3*(A+Bb/3), 2: r3*Bb/2*np.sqrt(4/45)}), ("2p", 1, 1/3, {2: r3*Bb/np.sqrt(15)}), ("2p", 2, 2/3, {2: r3*Bb/np.sqrt(15)})]
a = lambda l, M: np.sqrt((l*l-M*M)/(4*l*l-1.))
def P(nm0, K, om):
    tot = 0; D0 = K*K/2+om
    for nm, M, f, s in chans:
        if nm != nm0: continue
        ls = list(range(M, LM+1)); m = len(ls); H = np.zeros((m*n, m*n)); v = np.zeros(m*n)
        for i, l in enumerate(ls):
            H[i*n:i*n+n, i*n:i*n+n] = T+l*(l+1)/2*V2-V1+(.125+D0)*S0
            if l in s: v[i*n:i*n+n] = src(s[l])
            if i+1 < m:
                c = -a(l+1, M)*(DD-(l+1)*V1)
                H[(i+1)*n:(i+2)*n, i*n:i*n+n] = -K*c; H[i*n:i*n+n, (i+1)*n:(i+2)*n] = -K*c.T
        tot += f*(v@np.linalg.solve(H, v))
    return tot
d1, d2 = 3*P("2s", 0., 5.)-st.PP(5., st.E, st.ch2s), 3*P("2p", 0., 5.)-st.PP(5., st.E, st.ch2p)
print("difference to sturm.py at k -> 0, omega = 5: %.1e %.1e" % (d1, d2)); ok = max(abs(d1), abs(d2)) < 1e-8
als = [.1/2**j for j in range(8)]; tt, gg = leggauss(8); out = []
for al in als:
    ed = np.linspace(np.log(al*al), 0., 13); s = 0
    for p, qq in zip(ed[:-1], ed[1:]):
        for ti, gi in zip(tt, gg):
            k = np.exp((qq-p)/2*ti+(p+qq)/2); K = k/al; s += (qq-p)/2*gi*k*k*(P("2s", K, K/al)-P("2p", K, K/al))
    out.append(-(2*al/np.pi)*s/al**5); print("alpha %.7f  log(1/alpha) %.4f  (E2s-E2p)/alpha^5 = %.6f" % (al, np.log(1/al), out[-1]), flush=True)
sl = np.diff(out)/np.log(2); print("slopes", sl.round(5), " 1/(3 pi) = %.5f" % (1/(3*np.pi)))
c = np.array(out)-np.log(1/np.array(als))/(3*np.pi); print("(E2s-E2p)/alpha^5 - log(1/alpha)/(3 pi):", c.round(5))
A3 = np.array([[np.log(1/x), 1, x, x*np.log(1/x)] for x in als[2:]]); f = np.linalg.lstsq(A3, np.array(out[2:]), rcond=None)[0]
print("fit s*log(1/alpha) + c + c1 alpha + c2 alpha log(1/alpha): s = %.5f, c = %.4f" % (f[0], f[1]))
ok = ok and abs(f[0]-1/(3*np.pi)) < 5e-4 and abs(c[-1]-c[-2]) < 1.5e-3
print("RESULT ok" if ok else "RESULT fail")
