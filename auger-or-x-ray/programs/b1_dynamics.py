# b1: designed one-dimensional model (program 1 of Section 8): it can refute the theorem, it cannot prove anything.
# sectors: a = decaying level; chi(r) = ion + electron, Coulomb tail with charge 1-2 lam; chi'(r) = excited ion (+1.0) + electron; b = level off the shell (+0.6);
# beta_m = photon, final ion; beta'_m = photon, excited final ion (+0.2). Not contained: a second level of equal symmetry, soft photons, the line shapes (see b2).
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
def run(lam, theta=1.0, Tl=3.0, dt=0.2, dr=0.25):
    T = Tl/lam**2; k = np.sqrt(.5); R = k*T*1.12+60; n = int(R/dr); r = dr*np.arange(1, n+1)
    dw = 2*np.pi/(1.15*T); om = np.arange(0.20, 0.56, dw); M = len(om); w0 = 0.375
    g = np.sqrt(theta)*lam
    u = 0.9*r*np.exp(-0.6*r); up = 0.5*r*np.exp(-0.7*r); G = 0.62*np.sqrt(om)
    h = lambda q: sp.diags([np.full(n-1, -.5/dr**2), 1/dr**2-q/(r+1), np.full(n-1, -.5/dr**2)], [-1, 0, 1])
    I = sp.identity(n); s = np.sqrt(dr); sw = np.sqrt(dw)
    col = lambda v: sp.csr_matrix(v.reshape(-1, 1)); D = lambda v: sp.diags(v)
    E = 0.0
    Ha = [[sp.csr_matrix([[E+0.3*lam]]), lam*s*col(u).T, lam*s*col(up).T, sp.csr_matrix([[0.4*lam]]), g*sw*col(G).T, None],
          [None, h(1-2*lam)-0.25*I+lam*D(np.exp(-r)), lam*D(1/(1+r)**2+0.3), lam*s*col(np.exp(-r)), None, None],
          [None, None, h(1-2*lam)+(1.0-0.25)*I, None, None, None],
          [None, None, None, sp.csr_matrix([[0.6]]), 0.5*g*sw*col(G).T, None],
          [None, None, None, None, D(om-w0+0.25*lam), 0.3*lam*sp.identity(M)],
          [None, None, None, None, None, D(om-w0+0.2)]]
    N = [1, n, n, 1, M, M]
    for i in range(6):
        for j in range(6):
            if i > j: Ha[i][j] = None if Ha[j][i] is None else Ha[j][i].T
    H = sp.bmat([[Ha[i][j] if Ha[i][j] is not None else sp.csr_matrix((N[i], N[j])) for j in range(6)] for i in range(6)], format='csc')
    A = (sp.identity(H.shape[0], format='csc')+0.5j*dt*H).tocsc(); lu = sla.splu(A, permc_spec='COLAMD')
    # golden rule from H_0 (lam = 0 Coulomb charge 1): energy normalised regular solution at 1/4 (discrete Numerov-free recursion on the same grid)
    f = np.zeros(n); f[0] = 1.
    q = 1/(r+1)+0.25
    f[1] = 2*f[0]-2*dr**2*q[0]*f[0]
    for i in range(1, n-1): f[i+1] = 2*f[i]-f[i-1]-2*dr**2*q[i]*f[i]
    # amplitude by the invariant f^2 + (f'/k(r))^2 far out
    j = n-400; kr = np.sqrt(2*q[j]); fp = (f[j+1]-f[j-1])/(2*dr); amp = np.sqrt((f[j]**2+(fp/kr)**2)*kr/k)
    f *= np.sqrt(2/(np.pi*k))/amp
    GA = 2*np.pi*(dr*np.sum(f*u))**2; GR = 2*np.pi*theta*0.62**2*w0; Gam = GA+GR
    psi = np.zeros(H.shape[0], complex); psi[0] = 1.; steps = int(round(T/dt)); res = []
    marks = {int(steps*x) for x in (1/6, 1/3, 2/3, 1)}
    for m in range(1, steps+1):
        psi = 2*lu.solve(psi)-psi
        if m in marks:
            t = m*dt; p = np.abs(psi)**2; c = np.cumsum([0]+N); far = np.concatenate([[False], r > lam**-.5, r > lam**-.5, [False], np.zeros(2*M, bool)])
            x = lam**2*t; d = 1-np.exp(-Gam*x)
            res.append((x, p[0], np.exp(-Gam*x), p[far].sum(), GA/Gam*d, p[c[4]:].sum(), GR/Gam*d))
    return GA, GR, res, H.shape[0]
for lam in [float(a) for a in sys.argv[1:]]:
    GA, GR, res, dim = run(lam)
    print("lam=%.3f dim=%d Gamma_A=%.4f theta*Gamma_R=%.4f" % (lam, dim, GA, GR), flush=True)
    for q in res: print("   lam^2 t=%.2f | stays %.4f (theory %.4f) | electron out %.4f (%.4f) | photon %.4f (%.4f) | max dev %.4f" % (q+(max(abs(q[1]-q[2]), abs(q[3]-q[4]), abs(q[5]-q[6])),)), flush=True)
rss(200); print("RESULT b1 done")
