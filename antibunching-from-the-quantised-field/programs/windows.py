"""Counts in short windows for a driven atom in a discretised field, first program. usage: windows.py atom|oscillator g [g ...]
Atom: levels 0, 1, 2.6 with dipole elements 1 and 1.2. Oscillator (control): levels 0, 1, 2 with elements 1 and sqrt 2.
H = E + sum w a*a + g D (a(G)+a*(G)) + 2 g^2 r cos(w_L t) D, NO rotating-wave approximation, at most two photons (interaction picture, Runge-Kutta).
The same quantities for the emission-only wave function psi^a of the paper. Rabi frequency 2 Gam (oscillator 0.5 Gam); the window begins 0.6 life times after the start."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np
def G2f(w): return w*np.exp((1-w*w)/4)                                        # G(w)^2, G(1) = 1
def mid(f,a,b,n=20000): x = a+(np.arange(n)+.5)*(b-a)/n; return float(np.sum(f(x))*(b-a)/n)
def pv(p): return mid(lambda x:(G2f(x)-G2f(p))/(x-p),0,2*p)+mid(lambda x:G2f(x)/(x-p),2*p,max(9,2*p+1))   # principal value
def run(g, E, D, ratio, wins, approx):
    n = len(E); Gam = 2*np.pi*g*g; t1 = .6/Gam; tend = t1+max(wins)+25.; dw = 2*np.pi/(1.25*tend+40); M = int(4.2/dw); w = (np.arange(M)+.5)*dw
    G = np.sqrt(G2f(w)*dw); r = ratio*Gam/(2*g*g)
    z = np.array([sum(D[a,b]**2*(mid(lambda x: G2f(x)/(x+E[b]-E[a]),0,9) if E[b]>E[a] else pv(E[a]-E[b])+1j*np.pi*G2f(E[a]-E[b])) for b in range(n) if D[a,b]) for a in range(n)])
    wL = 1+g*g*(z[0]-z[1]).real; L = np.zeros((n,n)); L[0,1] = D[0,1]; r2 = np.sqrt(2)
    def rhs(t,c):
        c0,c1,c2 = c
        if approx:
            R = np.zeros((n,n),complex); R[1,0] = g*g*r*np.exp(-1j*wL*t)*D[0,1]; R[0,1] = np.conj(R[1,0]); R[0,0] = -g*g*z[0]; R[1,1] = -g*g*z[1]
            x = G[None,:,None]*(L@c1)[:,None,:]; k = [R@c0, R@c1+g*np.outer(L@c0,G), np.tensordot(R,c2,(1,0))+g*(x+x.transpose(0,2,1))/r2]
        else:
            f = 2*g*g*r*np.cos(wL*t); d0,d1,d2 = D@c0, D@c1, np.tensordot(D,c2,(1,0)); x = G[None,:,None]*d1[:,None,:]
            k = [f*d0+g*(d1@G), f*d1+g*(np.outer(d0,G)+r2*(d2@G)), f*d2+g*(x+x.transpose(0,2,1))/r2]
        return [-1j*y for y in k]
    c = [np.zeros(n,complex),np.zeros((n,M),complex),np.zeros((n,M,M),complex)]; c[0][0] = 1
    N = int(tend/.125); h = tend/N; ph = [np.exp(-.5j*h*x) for x in (E+0j,E[:,None]+w,E[:,None,None]+w[:,None]+w)]
    P = lambda c:[a*b for a,b in zip(ph,c)]; add = lambda c,k,s:[a+s*b for a,b in zip(c,k)]
    for i in range(N):
        t = i*h; a = P(c); k1 = P(rhs(t,c)); k2 = rhs(t+h/2,add(a,k1,h/2)); k3 = rhs(t+h/2,add(a,k2,h/2)); k4 = rhs(t+h,P(add(a,k3,h)))
        c = add(P(add(add(add(a,k1,h/6),k2,h/3),k3,h/3)),k4,h/6)
        if i == 9: rss(100)
    u = np.clip(abs(w-1)-.25,0,None)/.45; th = np.where(u<.999,np.exp(1-1/np.maximum(1e-9,1-u*u)),0)      # colour filter
    out = []; dd = w[:,None]-w[None,:]; same = abs(dd)<1e-12; ds = np.where(same,1,dd)
    for De in wins:
        a,b = tend-t1-De, tend-t1; K = np.where(same,De,(np.exp(-1j*ds*a)-np.exp(-1j*ds*b))/(1j*ds)); B = dw/(2*np.pi)*th[:,None]*th*K
        X = np.tensordot(c[2],B.T,(1,0)).transpose(0,2,1)                      # b acting on the first photon
        g1 = np.sum(c[1].conj()*(c[1]@B.T)).real+2*np.sum(c[2].conj()*X).real; g2 = 2*np.sum(c[2].conj()*(X@B.T)).real; out.append((g1,g2))
    return Gam,out,c
kind = sys.argv[1]; s2 = 2**.5
E,D,q = (np.array([0,1,2.6]),np.array([[0,1,0],[1,0,1.2],[0,1.2,0.]]),2.) if kind=='atom' else (np.array([0,1,2.]),np.array([[0,1,0],[1,0,s2],[0,s2,0.]]),.5)
for g in map(float,sys.argv[2:]):
    Gam = 2*np.pi*g*g; W = [d for d in (4,8,16,32,64) if d*Gam<=1]; A = run(g,E,D,q,W,False)
    if kind=='oscillator':
        for d,(a,b) in zip(W,A[1]): print('VALUE oscillator_g%.2f_D%d %.5f   Gam*Delta %.3f  G1 %.4e'%(g,d,b/a**2,d*Gam,a))
        continue
    B = run(g,E,D,q,W,True)
    for d,(a,b),(x,y) in zip(W,A[1],B[1]):
        print('VALUE %s_g%.2f_D%d %.5f   Gam*Delta %.3f  G1 %.4e  psi^a: %.5f, G1 %.4e'%(kind,g,d,b/a**2,d*Gam,a,y/x**2,x))
    print('VALUE distance_%s_g%.2f %.4f   lost by the cut at two photons %.4f'%(kind,g,np.sqrt(sum(np.sum(abs(x-y)**2) for x,y in zip(A[2],B[2]))),np.sqrt(abs(1-sum(np.sum(abs(x)**2) for x in B[2])))),flush=True)
print('memory %.0f MB'%rss(100)); print('RESULT done')
