"""Theorem 3(ii) in a model: two correlated electrons, s waves only, H = sum(-1/2 d_i^2 - 2/r_i) + 1/max(r_1, r_2), symmetric states, source r_1 e^{-2 r_1} r_2^2 e^{-r_2} + (1 <-> 2).
Program 1 uses ONLY eigenvalues of boxes with radius L near R (total phase = n pi at a level), program 2 the packet in time. Both use the grid 0.2, so this is not a statement on helium."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np, mpmath as mp
from scipy.sparse import diags, kron, identity
from scipy.sparse.linalg import eigsh
mp.mp.dps = 15; dr, s, Ec, R = .2, 8., -1.25, 24.
def h1(n): r = dr*np.arange(1, n+1); return r, diags([1/dr**2-2/r, -.5/dr**2*np.ones(n-1), -.5/dr**2*np.ones(n-1)], [0, 1, -1])
src = lambda r: np.outer(r*np.exp(-2*r), r**2*np.exp(-r))+np.outer(r**2*np.exp(-r), r*np.exp(-2*r)); ion = np.linalg.eigvalsh(h1(400)[1].toarray())[0]
def H(L, E): k = mp.sqrt(2*(E-ion)); return complex(mp.mpc(mp.coulombg(0, -1/k, k*L), mp.coulombf(0, -1/k, k*L)))
P = []; dph = lambda L, E, h=1e-4: np.angle(H(L, E+h)/H(L, E-h))/(2*h)
for L in np.arange(R-1.8, R+1.81, .6):
    n = int(round(L/dr))-1; r, h = h1(n); I = identity(n); w, v = eigsh((kron(h, I)+kron(I, h)+diags((1/np.maximum.outer(r, r)).ravel())).tocsc(), k=36, sigma=Ec, which='LM')
    lev = [(w[i], (v[:, i]@src(r).ravel())**2) for i in np.argsort(w) if abs(v[:, i]@v[:, i].reshape(n, n).T.ravel()-1) < 1e-6 and ion+.04 < w[i] < -.55]; L = (n+1)*dr
    for j, (E, c) in enumerate(lev): q = np.sqrt(2*(E-ion)+2/R); P.append((E, j*np.pi+np.angle(H(R, E)/H(L, E))+(2/dr*np.arcsin(q*dr/2)-q)*(R-L), c*dph(L, E)/dph(R, E)))
P.sort(); E, ph, c = np.array(P).T; d = ph-np.unwrap(np.angle([H(R, e) for e in E])); d = d-np.pi*np.round((d-d[0])/np.pi)
for i in range(1, len(d)): d[i:] -= np.pi*np.round((d[i]-d[i-1])/np.pi)
m = abs(E-Ec) < 3.4/s; f = np.polynomial.Chebyshev.fit(E[m], d[m], 9); g = np.linspace(E[m][0], E[m][-1], 301); C = np.array([dph(R, e) for e in g]); t = f.deriv()(g)
rho = np.exp(-(g-Ec)**2*s*s+np.polynomial.Chebyshev.fit(E[m], np.log(c[m]), 9)(g))*(C+t); rho /= rho.sum(); kk = np.sqrt(2*(g-ion)); qR = (rho/(2*kk**5*R*R)).sum()
print('boxes levels=%d fit=%.0e coulomb=%.4f half_scattering=%.4f q_R=%.4f mean_energy=%.6f' % (m.sum(), abs(f(E[m])-d[m]).max(), (rho*C).sum(), (rho*t).sum(), qR, (rho*g).sum()), flush=True)
n = 549; r, h = h1(n); h = h.toarray(); w, v = np.linalg.eigh(h); dt = .05                         # 2 pi/dt > 4/dr^2, no aliasing
U = (v*np.exp(-.5j*w*dt))@v.T; eV = np.exp(-1j*dt/np.maximum.outer(r, r)); F = src(r); out = (r > R+1e-9)+.5*(abs(r-R) < 1e-9); y = np.zeros((n, n), complex); x = -5.5*s; N = []; tt = []
a = lambda t: np.exp(-t*t/(2*s*s)-1j*Ec*t)
for j in range(int(round((84+5.5*s)/dt))):
    y -= .5j*dt*a(x)*F; y = U@y@U.T; y *= eV; y = U@y@U.T; x += dt; y -= .5j*dt*a(x)*F; q = abs(y)**2; N.append(2*(q.sum(0)*out).sum()-out@q@out); tt.append(x)
    if j == 5: check(290)
u = 1-np.array(N)/N[-1]; e = (np.conj(y)*(h@y+y@h+y/np.maximum.outer(r, r))).sum().real/(abs(y)**2).sum()
print('packet2 T=%.4f mean_energy=%.6f' % (tt[0]+dt*(u.sum()-.5*(u[0]+u[-1])), e)); print('RESULT a7 done, %.0f MB' % check(290))
