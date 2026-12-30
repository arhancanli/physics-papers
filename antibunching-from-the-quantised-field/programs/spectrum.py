"""Spectrum off resonance: number of photons per field mode against Gam S_T(x) of the paper, with the right sign of x and with the mirrored one (control).
Rescaled two-level atom with constant coupling (Markovian by itself in the continuum limit), frame turning with w_L, 260 modes x_j = (w-w_L)/g^2, at most two photons, Gam = 1, Omega = 1.1, detuning s-s_0 = 2, T = 1.4."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np
Gam,Om,det,T = 1.,1.1,2.,1.4; M = 260; X = 65.; dx = 2*X/M; x = -X+(np.arange(M)+.5)*dx; G = np.full(M,np.sqrt(Gam*dx/(2*np.pi)))
e = np.array([0.,-det]); r2 = np.sqrt(2)
def rhs(c):
    a,b,d = c; A = Om/2*a[::-1]; B = Om/2*b[::-1]; D = Om/2*d[::-1]; y = np.outer(G,b[1])
    A[1] += b[0]@G; B[0] += G*a[1]; B[1] += r2*(d[0]@G); D[0] += (y+y.T)/r2; return [-1j*A,-1j*B,-1j*D]
c = [np.array([1,0],complex),np.zeros((2,M),complex),np.zeros((2,M,M),complex)]; n = 1400; h = T/n
ph = [np.exp(-.5j*h*z) for z in (e,e[:,None]+x,e[:,None,None]+x[:,None]+x)]; P = lambda c:[a*b for a,b in zip(ph,c)]; add = lambda c,k,s:[a+s*b for a,b in zip(c,k)]
for i in range(n):
    a = P(c); k1 = P(rhs(c)); k2 = rhs(add(a,k1,h/2)); k3 = rhs(add(a,k2,h/2)); k4 = rhs(P(add(a,k3,h))); c = add(P(add(add(add(a,k1,h/6),k2,h/3),k3,h/3)),k4,h/6)
    if i==5: rss(100)
num = (np.sum(abs(c[1])**2,0)+2*np.sum(abs(c[2])**2,(0,2)))/dx
sm = np.array([[0,1],[0,0]],complex); sp = sm.T; I = np.eye(2); nn = sp@sm; K = -det*nn+Om/2*(sm+sp)
L = -1j*(np.kron(K,I)-np.kron(I,K.T))+Gam*(np.kron(sm,sp.T)-.5*np.kron(nn,I)-.5*np.kron(I,nn.T)); w,v = np.linalg.eig(L); vi = np.linalg.inv(v)
m = 280; q = T/m; E = [(v*np.exp(w*q*k))@vi for k in range(m)]; R = (v*np.exp(w*q/2))@vi@np.array([1,0,0,0],complex); C = np.zeros((m,m),complex)
for j in range(m):
    X0 = (sm@R.reshape(2,2)).reshape(4)
    for i in range(j,m): C[i,j] = np.trace(sp@(E[i-j]@X0).reshape(2,2)); C[j,i] = np.conj(C[i,j])     # c(tau_i, tau_j)
    R = E[1]@R
tau = (np.arange(m)+.5)*q
def S(y): f = np.exp(-1j*y*tau); return (f@C@f.conj()).real*q*q/(2*np.pi)*Gam                         # e^{-ix(tau'-tau)}
sel = np.where(abs(x)<12)[0]; a = np.array([S(x[j]) for j in sel]); b = np.array([S(-x[j]) for j in sel]); f = num[sel]
for y in (-4,-3,-2,-1,0,1,2,3,4): j = int(np.argmin(abs(x[sel]-y))); print('x %6.2f  field %.5f  formula %.5f  mirrored %.5f'%(x[sel][j],f[j],a[j],b[j]))
print('VALUE spectrum_L1_formula %.4f'%(np.sum(abs(f-a))/np.sum(f))); print('VALUE spectrum_L1_mirrored %.4f'%(np.sum(abs(f-b))/np.sum(f)))
# length gauge and velocity gauge give the same level shift: z_0 = c_A - lambda_0, one-dimensional atom, weight |G|^2 dk ~ om e^{-om}
N = 300; hh = 18./N; z = -9+(np.arange(N)+.5)*hh; H = np.diag(2/hh**2-2/np.sqrt(z*z+1))-np.diag(np.ones(N-1),1)/hh**2-np.diag(np.ones(N-1),-1)/hh**2
ev,U = np.linalg.eigh(H); d = U.T@(z*U[:,0]); t = ev-ev[0]; om = (np.arange(4000)+.5)*.004; k = om*np.exp(-om)*.004
z0 = np.sum(k[:,None]*(t*d)**2/(t+om[:,None])); lam = np.sum(om*k)*np.sum(d*d)-np.sum((om*om*k)[:,None]*d*d/(t+om[:,None]))
print('VALUE shift_velocity %.6f'%z0); print('VALUE shift_length %.6f'%(np.sum(k)*np.sum(t*d*d)-lam))
print('memory %.0f MB'%rss(110)); print('RESULT done')
