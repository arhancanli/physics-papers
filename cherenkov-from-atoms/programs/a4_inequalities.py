# random tests of every inequality used in the proof (floating point)
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(90)
import numpy as np
from math import pi
from crystal import Crystal,ghball
import bound
rng=np.random.default_rng(5); mx={}
def rec(k,x): mx[k]=max(mx.get(k,0),float(x))
nr=lambda A: np.linalg.norm(A,2)
for r0 in (.5,.2,.1):
    cr=Crystal(r0,14 if r0>.15 else 18)
    for _ in range(14):
        n=rng.uniform(1.1,2.2); w=np.exp(rng.uniform(np.log(.01),np.log(.1))); c=bound.consts(w,n,r0)
        if c is None: continue
        ainv=4*pi/3+c['b0']; Km=c['Km']; v=min(.999,rng.uniform(.95,1.5)/n); kz=w/v
        if kz>=Km: continue
        ph=rng.uniform(0,2*pi); kh=np.array([np.cos(ph),np.sin(ph),0]); fh=np.array([-np.sin(ph),np.cos(ph),0]); tm=np.sqrt(Km**2-kz**2)
        def eps(t):
            K=t*kh+np.array([0,0,kz]); k2=K@K; g=float(ghball(np.array([np.sqrt(k2)*r0]))[0])
            Gam=4*pi*(w*w*np.eye(3)-np.outer(K,K))/(k2-w*w); N=ainv*np.eye(3)-cr.M(K,w); B=N+g*g*Gam
            return K,g,B,np.eye(3)+4*pi*g*g*np.linalg.inv(B)
        def C(t):
            K,g,B,e=eps(t); th=np.arctan2(t,kz); e2=np.cos(th)*kh-np.sin(th)*np.array([0,0,1.]); e3=K/np.linalg.norm(K); O=np.array([fh,e2,e3]); q=O@e@O.T
            return q[:2,:2]-np.outer(q[:2,2],q[2,:2])/q[2,2]-n*n*np.eye(2),q
        t=rng.uniform(0.02,1)*tm; K,g,B,e=eps(t); C0,q=C(t)
        rec('|B-b0|/(b0-b)',nr(B-c['b0']*np.eye(3))/(c['b0']-c['b'])); rec('|eps-n2|/eta',nr(e-n*n*np.eye(3))/c['eta']); rec('|C|/eta',nr(C0)/c['eta'])
        rec('evenness of C',nr(C(-t)[0]-C0)/c['eta'])
        s2=rng.uniform(0.02,1)*tm; eta=c['eta']; m0=eta; m1=c['e1']+2*eta/kz; m2=c['e2']+4*c['e1']/kz+5.3*eta/kz**2; d=n*n-eta
        L=.5*(m2+2*(m2*m0+m1**2)/d+(4*m0*m1**2+m0**2*m2)/d**2+2*m0**2*m1**2/d**3)
        if abs(s2-t)>.05*tm: rec('Lipschitz/L',nr(C(s2)[0]-C0)/abs(s2**2-t**2)/L)
        # reduction: Im f*(N-i d)^{-1} f against Im y*(A)^{-1}y with 4 pi, small shift
        b=rng.uniform(-.5,.5,2); f=cr.f(K[:2],w,v,b); f0=g*4j*pi*(w*np.array([0,0,1.])-K/v)/(K@K-w*w); fp=f-f0
        y=np.array([0,0,1.])-1j*w*g*np.linalg.solve(B,fp); N=B-g*g*4*pi*(w*w*np.eye(3)-np.outer(K,K))/(K@K-w*w)
        A=(K@K)*np.eye(3)-np.outer(K,K)-w*w*e; Q1=np.vdot(f,np.linalg.solve(N,f)); BiN=np.linalg.solve(B,f)
        P0=1j/w*np.array([0,0,1.]); GP=4*pi*(w*w*np.eye(3)-np.outer(K,K))/(K@K-w*w)@P0; J=1j/w*y
        Q2=np.vdot(f,BiN)+4*pi*w*w*np.vdot(J,np.linalg.solve(A,J))-2*np.vdot(J,GP).real+np.vdot(GP,A@GP).real/(4*pi*w*w)
        rec('Woodbury identity',abs(Q1-Q2)/(abs(Q1)+abs(np.vdot(f,BiN))+abs(np.vdot(J,GP))))
        G=cr.GP[(cr.GP**2).sum(1)>0]; k=np.sqrt((G**2).sum(1)); fs=-4j*pi/v*((ghball(k*r0)/k**2*np.exp(-1j*(G@b)))[:,None]*G).sum(0)
        rho=np.hypot(*b); rec("|f'_0| v/(2m/rho)",np.linalg.norm(fs)*v/bound.ebfield(r0,rho)); rec("|f'-f'_0| v/(|K| p)",np.linalg.norm(fp-np.append(fs,0))*v/np.linalg.norm(K)/bound.PP[r0])
        rec("Im f'_0",abs(fs.imag).max()*v)
for k,x in mx.items(): print(f'{k:28s} max {x:.3g}')
print('MB',round(guard.mem()))
