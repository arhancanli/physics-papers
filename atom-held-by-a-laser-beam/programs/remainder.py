# Test of the remainder on the hydrogen atom itself, written independently of the other programs (nucleus fixed, homogeneous field F z cos(omega t), z unbounded).  Sturmian basis with analytic matrices, l = 0..10;
# T_1..T_N by the recursion; then the evolution over 50 optical cycles, started in T(0)u, against e^{-iVt}T(t)u and against the proved bound R_0 t (bound.py without magnetic terms).
# Limits of the test: finite basis (continuum = pseudostates below 100 a.u.; a cut at 3 a.u. makes z T_6 and z T_8 too large by factors of about 40 and 900), field 48 times stronger than in Theorem 2,
# accuracy of the evolution about 3e-11 (rounding): larger than the true error for N = 6 and 8.
import os, sys, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
guard()
import numpy as np
from math import lgamma
from scipy.linalg import eigh, expm
import bound
om = 45.5633525291/1064*(1+1/1836.15267343); L, NB = 10, 40
def radial(l):          # S_n = t^{l+1} e^{-t/2} L_n^{2l+1}(t), t = 2r, normalised by h_n; h = p^2/2-1/r+1/2 acts as (n+l+1-1)/r on S_n
    lh = np.array([lgamma(n+2*l+2)-lgamma(n+1) for n in range(NB+3)]); O = np.zeros((NB, NB))
    for n in range(NB):
        O[n, n] = (2*n+2*l+2)/2
        if n+1 < NB: O[n, n+1] = O[n+1, n] = -(n+1)*math.exp((lh[n+1]-lh[n])/2)/2
    return lh, O, np.diag([float(n+l) for n in range(NB)])
rad = [radial(l) for l in range(L+1)]; ev, vec = [], []
for lh, O, H in rad: a, b = eigh(H, O); keep = a < 100; ev.append(a[keep]); vec.append(b[:, keep])
def zrad(l):            # int S^l_n r S^{l+1}_m dr = (1/4) int t^{2l+4} e^{-t} L_n^{2l+1} L_m^{2l+3}; L_n^{2l+1} = L_n-2L_{n-1}+L_{n-2} (exponent 2l+3); t L_m by the three-term recursion
    al = 2*l+3; lh1 = [lgamma(n+al+1)-lgamma(n+1) for n in range(NB+4)]; Z = np.zeros((NB, NB))
    for m in range(NB):
        t = {m: 2*m+al+1, m+1: -(m+1)}
        if m: t[m-1] = -(m+al)
        for n in range(NB): Z[n, m] = sum(c*t[j]*math.exp(lh1[j]-(rad[l][0][n]+rad[l+1][0][m])/2) for j, c in ((n, 1), (n-1, -2), (n-2, 1)) if j in t and j >= 0)/4
    return Z*(l+1)/math.sqrt((2*l+1)*(2*l+3))
off = np.cumsum([0]+[len(a) for a in ev]); D = off[-1]; e = np.concatenate(ev); z = np.zeros((D, D))
for l in range(L): b = vec[l].T@zrad(l)@vec[l+1]; z[off[l]:off[l+1], off[l+1]:off[l+2]] = b; z[off[l+1]:off[l+2], off[l]:off[l+1]] = b.T
e[0] = 0.; u = np.zeros(D); u[0] = 1; Pp = np.ones(D); Pp[0] = 0
print('basis %d states; h_c: ground state %.1e, first excited %.12f (3/8); alpha(omega) = %.8f' % (D, ev[0][0], np.sort(e)[1], sum(2*(z[0, 1:]**2*e[1:]/(e[1:]**2-om**2)))))
def alcut(cut): a0, b0 = eigh(rad[0][2], rad[0][1]); a1, b1 = eigh(rad[1][2], rad[1][1]); k1 = a1 < cut; m = b0[:, 0]@zrad(0)@b1[:, k1]; return sum(2*m*m*a1[k1]/(a1[k1]**2-om**2))
print('alpha(omega) against the energy cut (this test: 100 a.u.): '+', '.join('%g a.u. %.8f' % (c, alcut(c)) for c in (1, 3, 10, 100, 1e9))+'; paper 4.54938877')
def dress(N):           # coefficients of F^n
    T = [{0: u.copy()}]; V = [0.]*(N+1); g = lambda n, m: T[n].get(m, 0*u)
    for n in range(1, N+1):
        t = {}
        for m in range(-n, n+1):
            y = z@(g(n-1, m-1)+g(n-1, m+1))/2-sum((g(n-j, m)*V[j] for j in range(1, n)), 0*u)
            if m == 0: V[n] = y[0]; t[0] = -Pp*y/np.where(Pp == 0, 1, e); t[0][0] = -.5*sum(g(j, q)@g(n-j, q) for j in range(1, n) for q in range(-n, n+1))
            else: t[m] = -Pp*y/(e-m*om); t[m][0] = y[0]/(m*om)
        T.append(t)
    return T, V
F = .002; per = 2*math.pi/om; ns = 700; dt = per/ns; c1, c2 = .5-math.sqrt(3)/6, .5+math.sqrt(3)/6; a1, a2 = .25+math.sqrt(3)/6, .25-math.sqrt(3)/6
def ex(c): w, Q = np.linalg.eigh(np.diag(e/2)+c*z); return (Q*np.exp(-1j*dt*w))@Q.T            # fourth-order commutator-free step: two exponentials
f = lambda t: F*math.cos(om*t); half = np.eye(D, dtype=complex)
for i in range(ns//2): t0 = i*dt; f1, f2 = f(t0+c1*dt), f(t0+c2*dt); half = ex(a2*f1+a1*f2)@(ex(a1*f1+a2*f2)@half)
Uper = half.T@half                      # H(t) real, H(T-t) = H(t): second half = transpose of the first
print('unitarity of the period map %.1e; its asymmetry %.1e' % (np.linalg.norm(Uper.conj().T@Uper-np.eye(D), 2), np.linalg.norm(Uper-Uper.T, 2)))
W = {2: [.2852, .2512], 4: [.3284, .2832, .1737, .1385], 6: [.3403, .2734, .197, .1635, .111, .0814], 8: [.2454, .2071, .1598, .113, .0775, .0616, .0518, .0443]}
for N in (2, 4, 6, 8):
    T, V = dress(N); T0 = sum(F**n*x for n in range(N+1) for x in T[n].values()); vv = sum(V[n]*F**n for n in range(N+1)); y = T0.astype(complex); err = []; lk = []
    for c in range(1, 51): y = Uper@y; err.append(np.linalg.norm(y-np.exp(-1j*vv*c*per)*T0)); bad = 0
    ctl = np.linalg.norm(y-np.exp(1j*vv*50*per)*T0)
    R0 = bound.run(bound.Fl, F, om, N, 0, W[N], 4.5494, C=1e40, spin=False)['R'][0]
    res = F*sum(np.linalg.norm(z@x) for x in T[N].values())*F**N+sum(F**(i+j)*abs(V[j])*sum(np.linalg.norm(x) for x in T[i].values()) for i in range(1, N+1) for j in range(2, N+1) if i+j > N)
    print('F = %.3f, N = %d: true |Psi - e^{-iVt}T u| after 50 cycles %.2e (largest on the way %.2e); exact residual x t %.2e; proved bound R_0 t %.2e; control with the wrong sign of V %.1e' % (F, N, err[-1], max(err), res*50*per, R0*50*per, ctl))
T, V = dress(8); F1 = 4.2013e-5; TA = 2.4188843265864e-17*(1+1/1836.15267343)
print('Theorem 2 field, frozen atom: F |z T_8| exact %.2e per s (proved 6.06e-6); |V_4| exact %.2e (proved 1.19e-12), |T-1| exact %.3e (proved 1.23e-4); inverse gap at 8 photons %.1f' % (F1**9*sum(np.linalg.norm(z@x) for x in T[8].values())/TA, abs(V[4])*F1**4, np.linalg.norm(sum(F1**n*x for n in range(1, 9) for x in T[n].values())), 1/(.375-8*om)))
print('RESULT remainder done')
