#!/usr/bin/env python3
"""Formulas of Sections 2 to 4 at one-photon order, coefficient of alpha, Lam=1 (floating point; NOT part of the proof).
 T1  Re w(P-q)+|q|/2 >= Re w(P) for complex |P|<=1/4, real q                                               (3.7)
 T2  g(p,q)=[w(p)w(q)*]_{++} and j(p,p)=p/omega(p)                                                          (3.3), (4.13)
 T3  overlap of dressed electrons: 1-m0 = (alpha/(3 pi))|P-Q|^2 log(Lam/sig)+..., m1 without a logarithm      Lemma 3.4
 T4  dressed vertex: no term linear in P-Q                                                                  Lemma 4.3(a)
 T5  the same for the correction of the coupling by the kernel K_1                                          Lemma 4.3(c)
--control: one polarisation vector parallel to k. T3 must then fail."""
import sys,resource
import numpy as np
CONTROL='--control' in sys.argv; bad=[]
def need(name,ok):
    if not ok: bad.append(name)
rng=np.random.default_rng(5)
s=np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex); I2=np.eye(2)
a=np.array([np.block([[0*I2,x],[x,0*I2]]) for x in s]); be=np.diag([1,1,-1,-1]).astype(complex); I4=np.eye(4)
om=lambda p: np.sqrt(1+(p*p).sum(-1))
dot=lambda p: np.einsum('...i,iab->...ab',p,a)
def w4(p):
    w=om(p)[...,None,None]; return ((1+w)*I4+be@dot(p))/np.sqrt(2*w*(1+w))
H=lambda M: np.conj(np.swapaxes(M,-1,-2))
lam=lambda p,sg: .5*(I4+sg*(dot(p)+be)/om(p)[...,None,None])
# T1
P=rng.normal(size=(400000,3))+1j*rng.normal(size=(400000,3)); P*=(.25*rng.random(400000)**(1/6)/np.sqrt((abs(P)**2).sum(1)))[:,None]
q=rng.normal(size=(400000,3)); q*=(10**rng.uniform(-3,2,400000)/np.sqrt((q*q).sum(1)))[:,None]; Q=np.sqrt((q*q).sum(1))
r=((om(P-q)-om(P)).real)/Q; print("T1 min of Re(w(P-q)-w(P))/|q| = %.4f (needed > -0.5)"%r.min()); need("T1",r.min()>-.5)
# T2
p=rng.normal(size=3);q=rng.normal(size=3); wp,wq=om(p),om(q); c=lambda w: np.sqrt((1+w)/2/w)
g=(w4(p)@H(w4(q)))[:2,:2]; g2=c(wp)*c(wq)*(I2+(p@q*I2+1j*np.einsum('i,iab->ab',np.cross(p,q),s))/((1+wp)*(1+wq)))
j=np.array([(w4(p)@x@H(w4(p)))[:2,:2] for x in a]); d2=(abs(g-g2).max(),max(abs(j[i]-p[i]/wp*I2).max() for i in range(3))); print("T2 defects %.1e %.1e"%d2); need("T2",max(d2)<1e-12)
# photon quadrature (Lam=1): k=t n, product rule on the sphere
def quad(sig,nr=40,nt=16,nf=32):
    x,w=np.polynomial.legendre.leggauss(nr); L=np.log(1/sig); t=np.exp(-L/2+L/2*x); wr=w*L/2*t**3
    c,wc=np.polynomial.legendre.leggauss(nt); f=2*np.pi*(np.arange(nf)+.5)/nf
    C,F=np.meshgrid(c,f,indexing='ij'); S=np.sqrt(1-C*C); n=np.stack([S*np.cos(F),S*np.sin(F),C],-1).reshape(-1,3); wn=np.repeat(wc*2*np.pi/nf,nf)
    e1=np.stack([C*np.cos(F),C*np.sin(F),-S],-1).reshape(-1,3); e2=np.stack([-np.sin(F),np.cos(F),0*F],-1).reshape(-1,3)
    if CONTROL: e2=n   # deliberate mistake: one polarisation parallel to k
    k=t[:,None,None]*n; W=wr[:,None]*wn; T=np.broadcast_to(t[:,None],W.shape)
    return [(k.reshape(-1,3),np.broadcast_to(e,k.shape).reshape(-1,3),W.ravel(),T.ravel()) for e in (e1,e2)]
def amp(P,k,ep,t):   # 4-spinor (4x2) one-photon amplitude / e : R v.a u(P), v=(2pi)^{-3/2}(2k)^{-1/2} eps
    u=H(w4(P))[:,:2]; D=t+om(P-k)-om(P); v=(2*np.pi)**-1.5/np.sqrt(2*t)
    return (v/D)[:,None,None]*(lam(P-k,1)@(dot(ep)@u))
e2=4*np.pi
def Mone(P,Q,sig):
    M=np.zeros((2,2),complex); NP=0;NQ=0
    for k,ep,W,t in quad(sig):
        A,B=amp(P,k,ep,t),amp(Q,k,ep,t)
        # Om in the 2-spinor (FW) representation: w4(P-k) A
        Af,Bf=(w4(P-k)@A)[:,:2],(w4(Q-k)@B)[:,:2]
        M+=e2*np.einsum('i,iba,ibc->ac',W,Af.conj(),Bf); NP+=e2*np.einsum('i,iba,ibc->ac',W,Af.conj(),Af)[0,0].real; NQ+=e2*np.einsum('i,iba,ibc->ac',W,Bf.conj(),Bf)[0,0].real
    return M-(NP+NQ)/2*I2
P0,Q0=np.array([.03,-.02,.05]),np.array([-.04,.01,.02]); w=P0-Q0; x=np.cross(P0,Q0)
rows=[]
for sig in (1e-3,1e-4,1e-5,1e-6):
    M=Mone(P0,Q0,sig); m0=np.trace(M).real/2; m1=(np.einsum('i,iab->ab',x,s)@(M-m0*I2)).trace().imag/2/(x@x)
    print("T3 sig %.0e  -m0/|w|^2 %.5f  (1/3pi)log %.5f  difference %.5f   m1 %.5f"%(sig,-m0/(w@w),np.log(1/sig)/3/np.pi,-m0/(w@w)-np.log(1/sig)/3/np.pi,m1)); rows.append((-m0/(w@w)-np.log(1/sig)/3/np.pi,m1))
need("T3 slope 1/(3 pi)",abs(rows[3][0]-rows[1][0])<2e-3); need("T3 m1 without logarithm",abs(rows[3][1]-rows[1][1])<2e-3)
def gh(p,q): return w4(p)@H(w4(q))
def vert(P,Q,sig):
    V=np.zeros((2,2),complex);NP=NQ=0; g0=gh(P,Q)[:2,:2]-I2
    for k,ep,W,t in quad(sig):
        A,B=amp(P,k,ep,t),amp(Q,k,ep,t); Af,Bf=(w4(P-k)@A)[:,:2],(w4(Q-k)@B)[:,:2]
        G=gh(P-k,Q-k)[:,:2,:2]-I2
        V+=e2*np.einsum('i,iba,ibc,icd->ad',W,Af.conj(),G,Bf); NP+=e2*np.einsum('i,iba,ibc->ac',W,Af.conj(),Af)[0,0].real; NQ+=e2*np.einsum('i,iba,ibc->ac',W,Bf.conj(),Bf)[0,0].real
    return V-(NP+NQ)/2*g0
def coup(P,Q,sig):   # <Om_P| a.A K1hat |Om_Q> + <Om_P|K1hat a.A|Om_Q>, K1hat=[L+(p)L-(q)+L-(p)L+(q)]/(w+w'), order e^2; K_1 kernel = V^(p-q) K1hat
    def K1(p,q): return (lam(p,1)@lam(q,-1)+lam(p,-1)@lam(q,1))/(om(p)+om(q))[...,None,None]
    uP,uQ=H(w4(P))[:,:2],H(w4(Q))[:,:2]; V=np.zeros((2,2),complex)
    for k,ep,W,t in quad(sig):
        v=(2*np.pi)**-1.5/np.sqrt(2*t); A,B=amp(P,k,ep,t),amp(Q,k,ep,t); E=dot(ep)
        # one photon on the left, annihilated/created by a.A next to it; K1 acts at the electron momenta present there
        V+=e2*np.einsum('i,iba,ibc,cd->ad',W*v,A.conj(),E@np.broadcast_to(K1(P[None],Q[None]),(len(k),4,4)),uQ)      # A creates after K1
        V+=e2*np.einsum('ba,ibc,icd,i->ad',uP.conj(),E@K1(P-k,Q-k),B,W*v)                                              # K1 then A annihilates
        V+=e2*np.einsum('i,iba,ibc,cd->ad',W*v,A.conj(),K1(P-k,Q-k)@E,uQ)                                              # A creates, then K1
        V+=e2*np.einsum('ba,bc,icd,i->ad',uP.conj(),K1(P[None],Q[None])[0],E@B,W*v)                                    # A annihilates, then K1
    return V
vals=[]
for tt in (1,.3,.1,.03,.01):
    P,Q=tt*P0,tt*Q0; w=np.linalg.norm(P-Q); S=np.linalg.norm(P)+np.linalg.norm(Q)
    vals.append((abs(vert(P,Q,1e-5)).max()/w/S,abs(coup(P,Q,1e-5)).max()/w/S))
    print("T4,T5 scale %.2f : |vertex|/(|P-Q|(|P|+|Q|)) %.5f   |coupling corr.|/(|P-Q|(|P|+|Q|)) %.5f"%((tt,)+vals[-1]))
need("T4 no linear term",vals[4][0]<1.5*vals[2][0]); need("T5 no linear term",vals[4][1]<1.5*vals[2][1])
print("RESULT "+("ok" if not bad else "fail: "+", ".join(bad)))
