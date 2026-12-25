# The same atom, separate method, no field operators: the golden-rule coefficient P_1 = |1_c(H_el) chi|^2 with
# chi = -2i int ds exp(i(H_el-E_0)s) c(s) (p1+p2) phi_0.  Finite differences of order 8, ground state by Lanczos, driven equation by Runge-Kutta.
# usage: a3_formula.py E,W ...       (E, W as in a2_dynamics.py)
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check()
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
n, h = 251, 0.6; x = (np.arange(n)-(n-1)/2)*h
c2 = np.array([-205/72, 8/5, -1/5, 8/315, -1/560])/h**2; c1 = np.array([0, 4/5, -1/5, 4/105, -1/280])/h; J = range(-4, 5)
L = sp.diags([c2[abs(j)]*np.ones(n-abs(j)) for j in J], J); D = sp.diags([np.sign(j)*c1[abs(j)]*np.ones(n-abs(j)) for j in J], J)
Id = sp.identity(n); h1 = (-L+sp.diags(-2/np.sqrt(x*x+1))).tocsr(); X1, X2 = np.meshgrid(x, x, indexing='ij')
Hel = (sp.kron(h1, Id)+sp.kron(Id, h1)+sp.diags((1/np.sqrt((X1-X2)**2+1)).ravel())).tocsr()
w, U = sl.eigsh(Hel, k=1, which='SA', v0=np.exp(-abs(X1)-abs(X2)).ravel(), tol=1e-9); E0 = w[0]; f0 = U[:, 0]/h*np.sign(U[:, 0].sum())
e1, ph = np.linalg.eigh(h1.toarray()); ph = ph/np.sqrt(h); I = e1[0]-E0; Pf = -1j*((sp.kron(D, Id)+sp.kron(Id, D))@f0)
Hel = Hel-E0*sp.identity(n*n)
def P1(o, width, Tm=26., dt=0.05, R=16.):
    om = I+o+np.linspace(-3*width, 3*width, 17); dw = om[1]-om[0]; f = np.exp(-(om-I-o)**2/(2*width**2)); f /= np.sqrt((f**2).sum())
    c = lambda s: 2*(np.sqrt(dw)*f*np.exp(-1j*om*s)).sum(); rhs = lambda s, y: -1j*(Hel@y+c(s)*Pf); y = np.zeros(n*n, complex); s = -Tm
    for i in range(int(round(2*Tm/dt))):
        k1 = rhs(s, y); k2 = rhs(s+dt/2, y+dt/2*k1); k3 = rhs(s+dt/2, y+dt/2*k2); k4 = rhs(s+dt, y+dt*k3); y = y+dt/6*(k1+2*k2+2*k3+k4); s += dt
    a = y.reshape(n, n); d = abs(a)**2*h*h; far = np.maximum(abs(X1), abs(X2)) > R
    return d[far].sum(), [2*(abs((a*ph[:, k][:, None]).sum(0)*h)**2)[abs(x) > R].sum()*h for k in range(3)]
print('E0 = %.4f   levels of the ion %s   ionisation energy %.4f' % (E0, ' '.join('%.4f' % e for e in e1[:3]), I))
for a in sys.argv[1:]:
    e, wd = map(float, a.split(',')); r = P1(e, wd); guard.mem()
    print('E-I = %+.2f  P_1 = %.4f  lines %s' % (e, r[0], ' '.join('%.4f' % l for l in r[1])), flush=True)
print('RESULT a3 done   memory %.0f MB' % guard.mem())
