"""Theorem 1 without perturbation theory: the full time-dependent equation of hydrogen with the pulse of Theorem 1, l = 0..4, B-splines (order 8), eigenbasis of each H_l, Runge-Kutta in the
interaction picture. After the pulse chi = v(H)Psi; T_R is integrated exactly in t; the reference uses the TRUE energy distribution of the same run. Offset of order 1/R (at lambda = .001) removed."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np
from math import pi, sqrt
from scipy.interpolate import BSpline
from scipy.linalg import eigh
from scipy.sparse import csr_matrix, diags
from scipy.special import digamma
L = 340.; Rs = (120., 200.); p = 7; LM = 5; Jm, Jp, Ec, T, w = .9, 2.1, 1.5, 107.011, 2.
br = np.unique(np.round(np.concatenate([[0, .02, .05, .1, .18, .3, .45, .65, .9, 1.2, 1.55, 1.95], np.arange(2.4, L-.2, .5), [L], Rs]), 6))
br = np.array([x for x in br if x in Rs or x == L or not any(0 < abs(x-R) < .2 for R in Rs)]); kn = np.concatenate([[0]*p, br, [L]*p]); xg, wg = np.polynomial.legendre.leggauss(p+2)
h = np.diff(br); r = (br[:-1, None]+h[:, None]*(xg+1)/2).ravel(); W = (h[:, None]*wg/2).ravel(); N = len(kn)-p-1; B = BSpline.design_matrix(r, kn, p).tocsr()
dB = np.asarray(BSpline(kn, np.eye(N), p).derivative()(r)); dB = csr_matrix(np.where(abs(dB) < 1e-14, 0, dB))[:, 1:-1]; B = B[:, 1:-1]; q = lambda X, D, Y: (X.T@diags(D)@Y).toarray()
S = q(B, W, B); K0 = q(dB, W, dB)/2; V1 = q(B, W/r, B); V2 = q(B, W/r**2, B); DR = q(B, W, dB); OR = {R: q(B, W*(r < R), B) for R in Rs}; E, X, O, Jx = [], [], [], []
for l in range(LM):
    e, x = eigh(K0-V1+l*(l+1)/2*V2, S, overwrite_a=True); m = e < 12; e = e[m]; x = x[:, m]; E.append(e); X.append(x); j = np.where((e > Jm) & (e < Jp))[0]; Jx.append(j); O.append({R: x[:, j].T@OR[R]@x[:, j] for R in Rs})
D = [(l+1)/sqrt((2*l+1)*(2*l+3))*(X[l+1].T@(DR-(l+1)*V1)@X[l]) for l in range(LM-1)]; del OR, S, K0, V1, V2, DR, X; check(290)
of = np.concatenate([[0], np.cumsum([len(e) for e in E])]); EE = np.concatenate(E); A = lambda t: np.cos(pi*t/T)**30*np.cos(w*t) if abs(t) < T/2 else 0.
def rhs(t, y, lam):
    a = lam*A(t); o = np.zeros_like(y)
    if a == 0: return o
    z = np.exp(-1j*EE*t)*y
    for l in range(LM-1):
        u, v = z[of[l]:of[l+1]], z[of[l+1]:of[l+2]]; s = D[l]@np.column_stack([u.real, u.imag]); o[of[l+1]:of[l+2]] += s[:, 0]+1j*s[:, 1]; s = D[l].T@np.column_stack([v.real, v.imag]); o[of[l]:of[l+1]] -= s[:, 0]+1j*s[:, 1]
    return -a*np.exp(1j*EE*t)*o
def run(lam, dt=.05):
    y = np.zeros(of[-1], complex); y[0] = 1; ns = int(np.ceil(T/dt)); dt = T/ns; t = -T/2
    for _ in range(ns): k1 = rhs(t, y, lam); k2 = rhs(t+dt/2, y+dt/2*k1, lam); k3 = rhs(t+dt/2, y+dt/2*k2, lam); k4 = rhs(t+dt, y+dt*k3, lam); y = y+dt/6*(k1+2*k2+2*k3+k4); t += dt
    return [y[of[l]:of[l+1]][Jx[l]]*np.cos(pi*(E[l][Jx[l]]-Ec)/(Jp-Jm))**10 for l in range(LM)]
kp, km = sqrt(2*Jp), sqrt(2*Jm); ref = lambda R, e: R/np.sqrt(2*e)-(np.log(2*np.sqrt(2*e)*R)-1)/(2*e)**1.5+digamma(2+1j/np.sqrt(2*e)).real/(2*e)**1.5
def mean(chi, R):
    t1, t2 = .98*R/kp, 1.02*R/km; P = sum((abs(c)**2).sum() for c in chi); s = f = 0
    for l in range(LM): e = E[l][Jx[l]]; d = e[:, None]-e[None, :]; z = d == 0; F = np.where(z, t2-t1, (np.exp(1j*d*t2)-np.exp(1j*d*t1))/(1j*np.where(z, 1, d))); s += np.einsum('i,ij,j', chi[l].conj(), O[l][R]*F, chi[l]).real; f += (abs(chi[l])**2*ref(R, e)).sum()
    return t1+s/P, f/P, P
c0 = run(.001); base = {R: mean(c0, R) for R in Rs}; print('full E_1s=%.8f norm_a=%.5f' % (E[0][0], sqrt(base[Rs[0]][2])/.001), flush=True)
for lam in (.05, .1, .2):
    c = run(lam); b = sqrt(sum((abs(x-lam*f/.001)**2).sum() for x, f in zip(c, c0)))
    for R in Rs:
        a, f, P = mean(c, R); o = base[R]; bound = (2*b*(lam*4.11635+lam*.559467/(4*Jm))+R*(1.02/km-.98/kp)*b*b)/P
        print('full lambda=%g R=%g b/lambda^3=%.4f shift/lambda^2=%.4f bound/lambda^2=%.3f reference_moves/lambda^2=%.4f' % (lam, R, b/lam**3, (a-f-o[0]+o[1])/lam**2, bound/lam**2, (f-o[1])/lam**2), flush=True)
print('RESULT a6 done, %.0f MB' % check(290))
