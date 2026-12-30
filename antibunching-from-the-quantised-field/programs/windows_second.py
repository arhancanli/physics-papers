"""Counts in short windows, second program, written separately by another AI system from the statement alone: two levels (or an oscillator with four
levels: control) and 160 field modes up to 3.2 w_0, NO rotating-wave approximation, at most two photons, Strang splitting, colour filter, retarded-time window.
usage: windows_second.py atom|oscillator   Gam = g^2. Compared with the limit g -> 0 (Bloch equation)."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np
K = 160; dw = 3.2/K; w = (np.arange(K)+.5)*dw; s = np.sqrt(1/(2*np.pi))*w**1.5*np.exp(-(w*w-1)/2)
def ramp(x): x = np.clip(x,0,1); return np.where(x<=0,0,np.where(x>=1,1,1/(1+np.exp(np.clip(1/np.maximum(x,1e-9)-1/np.maximum(1-x,1e-9),-500,500)))))
th = ramp((w-.25)/.4)*ramp((2.6-w)/.9); fine = (np.arange(200000)+.5)*(8/200000); sf = fine**3*np.exp(-(fine**2-1))/(2*np.pi)
def pv(z):
    h = 8/200000; d = z-fine; m = abs(d)>h/4; f0 = z**3*np.exp(-(z*z-1))/(2*np.pi) if z>0 else 0
    return np.sum((sf[m]-f0*(fine[m]<2*z))/d[m])*h
def simulate(g,Om,x,E,tau0,taus,margin=12.,dt=.1):
    n = len(E); G = g*s*np.sqrt(dw); sh = [sum(x[b,a]**2*pv(E[a]-E[b]) for b in range(n)) for a in range(n)]; wL = E[1]-E[0]+g*g*(sh[1]-sh[0]); r2 = np.sqrt(2.)
    p0 = np.zeros(n,complex); p0[0] = 1; p1 = np.zeros((n,K),complex); p2 = np.zeros((n,K,K),complex); t0 = tau0/g**2; t = 0.; res = []
    for T in taus:
        tob = t0+T/g**2+margin; N = int(np.ceil((tob-t)/dt)); h = (tob-t)/N
        e0,e1,e2 = np.exp(-.5j*h*E),np.exp(-.5j*h*(E[:,None]+w)),np.exp(-.5j*h*(E[:,None,None]+w[:,None]+w))
        for i in range(N):
            amp = g*g*Om*np.cos(wL*(t+h/2)); a,b,c = p0*e0,p1*e1,p2*e2; A,B,C = a.copy(),b.copy(),c.copy()
            for m in range(1,5):
                u0 = x@(b@G+amp*a); u1 = x@(r2*(c@G)+a[:,None]*G+amp*b); u2 = np.tensordot(x,(G[:,None]*b[:,None,:]+b[:,:,None]*G)/r2+amp*c,1)
                f = -1j*h/m; a,b,c = u0*f,u1*f,u2*f; A += a; B += b; C += c
            p0,p1,p2 = A*e0,B*e1,C*e2; t += h
        L = T/g**2; nr = max(12,int(np.ceil(L/.4))); r = t0+(np.arange(nr)+.5)*L/nr; M = np.exp(1j*np.outer(t-r,w))*th*np.sqrt(dw/(2*np.pi)*L/nr)
        q2 = np.einsum('rk,nkl->nrl',M,p2,optimize=True); G2 = 2*np.sum(abs(q2@M.T)**2); G1 = np.sum(abs(p1@M.T)**2)+2*np.sum(abs(q2)**2); res.append((G1,G2)); rss(100)
    return res
def limit(Om,tau0,T,n=4000):
    sm = np.array([[0,1.],[0,0]]); K0 = Om/2*(sm+sm.T); P = sm.T@sm; f = lambda q: -1j*(K0@q-q@K0)+sm@q@sm.T-.5*(P@q+q@P)
    def path(q,T,n):
        h = T/n; out = []
        for i in range(n):
            out.append(q[1,1].real); k1=f(q);k2=f(q+h/2*k1);k3=f(q+h/2*k2);k4=f(q+h*k3); q = q+h/6*(k1+2*k2+2*k3+k4)
        return np.array(out),q
    g0 = np.array([[1,0],[0,0]],complex); _,q = path(g0,tau0,2000); rr,_ = path(q,T,n); zz,_ = path(g0,T,n); h = T/n
    return np.sum(rr)*h, 2*np.sum(rr*(np.cumsum(zz)*h)[::-1])*h
taus = [.04,.08,.16,.32,.64]; ratio = lambda a,b: b*(1-a+b/2)/(a-b)**2                # 2 p_2 p_0/p_1^2 with p_1 = G1-G2, p_2 = G2/2
if sys.argv[1]=='atom': x,E,Om = np.array([[0,1.],[1,0]]),np.array([0,1.]),1.
else: n = 4; x = np.diag(np.sqrt(np.arange(1,n)),1); x = x+x.T; E = np.arange(n)*1.; Om = .6
if sys.argv[1]=='atom':
    for T in taus: a,b = limit(Om,.8,T); print('VALUE second_limit_%.2f %.4f   G1 %.5f'%(T,ratio(a,b),a))
for g in (.2,.1414,.1):
    for T,(a,b) in zip(taus,simulate(g,Om,x,E,.8,taus)): print('VALUE second_%s_g%.3f_%.2f %.4f   G1 %.5f  p0 %.4f  p1 %.4e  p2 %.3e'%(sys.argv[1],g,T,ratio(a,b),a,1-a+b/2,a-b,b/2),flush=True)
print('memory %.0f MB'%rss(100)); print('RESULT done')
