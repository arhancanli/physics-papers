"""Mollow lines from a discretised field, second program, written separately by another AI system: 76 modes, up to three photons, resonant drive, T = 1.5 life times,
constant coupling (Markovian by itself in the continuum limit): a test of the finite-time formula Gam S_T(x) (own integrator) and against S_T for a Rabi frequency 0.8 Omega (control). Gam = 1, frame turning with the laser."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np
K = 76; W = 22.; dx = 2*W/K; x = (np.arange(K)+.5)*dx-W; G = np.full(K,np.sqrt(dx/(2*np.pi)),np.float32); r2,r3 = np.sqrt(2),np.sqrt(3)
def field(Om,T,dt=.02):
    p = [np.array([1,0],np.complex64)]+[np.zeros((2,)+(K,)*m,np.complex64) for m in (1,2,3)]; ph = np.exp(-.5j*dt*x).astype(np.complex64); h = Om/2
    def phase():
        p[1][:] *= ph; p[2][:] *= ph[:,None]*ph; p[3][:] *= ph; p[3][:] *= ph[:,None]; p[3][:] *= ph[:,None,None]
    def V(a,b,c,d):                                                           # level 0 = ground state, 1 = excited
        A,B,C,D = (np.zeros_like(y) for y in (a,b,c,d)); A[0] = h*a[1]; A[1] = h*a[0]+b[0]@G; B[0] = h*b[1]+a[1]*G; B[1] = h*b[0]+r2*(c[0]@G)
        C[0] = h*c[1]+(G[:,None]*b[1]+b[1][:,None]*G)/r2; C[1] = h*c[0]+r3*(d[0]@G)
        D[0] = c[1][:,:,None]*G; D[0] += c[1][:,None,:]*G[:,None]; D[0] += c[1][None]*G[:,None,None]; D[0] /= r3; D[0] += h*d[1]; D[1] = h*d[0]; return A,B,C,D
    for i in range(int(round(T/dt))):
        phase(); a = tuple(p); S = [y.copy() for y in p]
        for m in range(1,5):
            a = V(*a); f = np.complex64(-1j*dt/m)
            for y,s in zip(a,S): y *= f; s += y
        p[:] = S; phase(); rss(100)
    return (np.sum(abs(p[1])**2,0)+2*np.sum(abs(p[2])**2,(0,1))+3*np.sum(abs(p[3])**2,(0,1,2)))/dx
def ST(Om,T,N=600):
    h = T/N; sm = np.array([[0,1.],[0,0]]); K0 = Om/2*(sm+sm.T); P = sm.T@sm; f = lambda q: -1j*(K0@q-q@K0)+sm@q@sm.T-.5*(P@q+q@P)
    L = np.array([f(e.reshape(2,2)).ravel() for e in np.eye(4,dtype=complex)]).T; ev,X = np.linalg.eig(L); E = X@np.diag(np.exp(ev*h))@np.linalg.inv(X)
    rs = [np.array([1,0,0,0],complex)]
    for i in range(N): rs.append(E@rs[-1])
    wt = np.ones(N+1); wt[0] = wt[-1] = .5; pop = np.array([r[3].real for r in rs]); cur = np.array([(sm@r.reshape(2,2)).ravel() for r in rs]).T; S = np.zeros(K)+np.sum(wt*wt*pop)*h*h
    for n in range(1,N+1):
        cur = E@cur[:,:N+1-n]; c = cur.reshape(2,2,-1)[0,1]; S += 2*np.real(np.exp(-1j*x*n*h)*np.sum(wt[:N+1-n]*wt[n:]*c))*h*h
    return S/(2*np.pi),np.sum(wt*pop)*h
for Om in (6.,2.):
    n = field(Om,1.5); s,Nbar = ST(Om,1.5); c = ST(.8*Om,1.5)[0]
    print('VALUE mollow_photons_field_%.0f %.4f'%(Om,np.sum(n)*dx)); print('VALUE mollow_photons_formula_%.0f %.4f'%(Om,Nbar))
    print('VALUE mollow_L1_%.0f %.4f'%(Om,np.sum(abs(n-s))/np.sum(s))); print('VALUE mollow_L1_wrong_drive_%.0f %.4f'%(Om,np.sum(abs(n-c))/np.sum(s)))
    for a,b,d in zip(x,n,s): print('CURVE %.0f %.4f %.5f %.5f'%(Om,a,b,d))
print('memory %.0f MB'%rss(100)); print('RESULT done')
