"""Limit formulas of the paper against the Bloch generator built from matrices, and the driven harmonic oscillator as a control.
usage: formulas.py   Prints lines VALUE name number."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np
def generator(K, sm, Ga):
    I = np.eye(len(K)); n = sm.conj().T@sm                                    # row-major vec: A X B -> kron(A, B^T)
    return -1j*(np.kron(K,I)-np.kron(I,K.T)) + Ga*(np.kron(sm,sm.conj())-.5*np.kron(n,I)-.5*np.kron(I,n.T))
def expm(A):
    w,v = np.linalg.eig(A); return (v*np.exp(w))@np.linalg.inv(v)
def stationary(L, n):
    r = np.linalg.svd(L)[2][-1].conj().reshape(n,n); return r/np.trace(r)
def g2(L, sm, r, t):
    n = len(sm); N = sm.conj().T@sm; X = sm@r@sm.conj().T; I0 = np.trace(X).real
    return np.trace(N@(expm(L*t)@X.reshape(-1)).reshape(n,n)).real/I0**2
sm = np.array([[0,1],[0,0]],complex); sp = sm.T; e = dict(pop=0.,spec=0.,integral=0.,g2=0.)
for Ga in (0.7,1.0,2.3):
    for Om in (0.11,0.8,3.1,9.0):
        L = generator(Om/2*(sm+sp),sm,Ga); r = stationary(L,2); Q = Ga**2+2*Om**2
        e['pop'] = max(e['pop'],abs(r[1,1]-Om**2/Q),abs(abs(np.trace(sm@r))**2-Om**2*Ga**2/Q**2))
        X0 = sm@r-np.trace(sm@r)*r; S = lambda z: Ga*Om**4/(2*np.pi*Q)*(z*z+Ga**2+Om**2/2)/((z*z+Ga**2/4)*((Om**2+Ga**2/2-z*z)**2+2.25*Ga**2*z*z))
        for x in np.linspace(-14,14,57):                                      # the projector on r removes the zero mode and does not act on X0
            Y = np.linalg.solve(-1j*x*np.eye(4)-L+np.outer(r.reshape(4),np.eye(2).reshape(4)),X0.reshape(4)).reshape(2,2)
            e['spec'] = max(e['spec'],abs(np.trace(sp@Y).real/np.pi/S(x)-1))
        z = np.tan((np.arange(400000)+.5)/400000*np.pi-np.pi/2); e['integral'] = max(e['integral'],abs(np.sum(S(z)*(1+z*z))*np.pi/400000/(2*Om**4/Q**2)-1))
        for t in (0.05,0.3,1.1,4.0):
            O1 = np.sqrt(complex(Om**2-Ga**2/16)); f = (1-np.exp(-.75*Ga*t)*(np.cos(O1*t)+.75*Ga/O1*np.sin(O1*t))).real
            e['g2'] = max(e['g2'],abs(g2(L,sm,r,t)-f))
for k in e: print('VALUE formula_error_%s %.1e'%(k,e[k]))
print('VALUE hydrogen_Gamma %.6f'%(4/3*(3/16)**3*(256*2**.5/243)**2))
# control: the same calculation with a harmonic oscillator (16 levels) in place of the atom; linear drive, linear damping
n = 16; a = np.diag(np.sqrt(np.arange(1,n)),1).astype(complex); Lo = generator(.3*(a+a.T),a,1.0); ro = stationary(Lo,n)
La = generator(.3*(sm+sp),sm,1.0); ra = stationary(La,2)
for t in (0.02,0.2,1.0,3.0):
    print('VALUE g2_atom_%.2f %.6f'%(t,g2(La,sm,ra,t))); print('VALUE g2_oscillator_%.2f %.6f'%(t,g2(Lo,a,ro,t)))
print('memory %.0f MB'%rss(100)); print('RESULT done')
