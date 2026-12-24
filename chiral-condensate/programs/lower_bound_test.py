# The lower bound F against the left side of inequality (5.2): 6000 exact quadratures (C, S multiples of 1) and 1500 random pairs (C, S) by Haar samples
import numpy as np
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lower_bound import low
rng=np.random.default_rng(7)
n=60; t=(np.arange(n)+.5)*2*np.pi/n
A,B=np.meshgrid(t,t,indexing='ij'); Z=np.stack([np.exp(1j*A).ravel(),np.exp(1j*B).ravel()]); Z=np.vstack([Z,1/(Z[0]*Z[1])])
vd=np.abs((Z[0]-Z[1])*(Z[1]-Z[2])*(Z[0]-Z[2]))**2; vd/=vd.sum(); T=Z.sum(0)
worst=(9,)
for k in range(6000):
    beta=rng.uniform(.05,.6); a,b,mu=rng.uniform(.5,1.2),rng.uniform(0,.08),rng.uniform(0,.008); c=np.exp(rng.uniform(-4,3)); ph=rng.uniform(0,np.pi)*(k%3>0); s=rng.uniform(0,6)
    u=1+c*np.exp(1j*ph)*Z*1.0; C=c*np.exp(1j*ph); w=vd*np.exp(beta/3*s*T.real); f=np.prod(abs(u)**2,0)
    fX=c*c*f*np.sum(1/abs(u)**2,0); fh=f*np.sum((C*Z/u).real,0)
    tr=np.sum(w*(fX-a*fh+(b+mu*(s*s-6))*f))-10*mu*abs(np.sum(w*f*T)); nrm=(1+c*c)**3
    d=tr/nrm-float(low(np.array([c,c,c]),3*ph,s*s,beta,a,b,mu))
    if d<worst[0]: worst=(d,beta,a,b,mu,c,ph,s,tr/nrm)
print("commuting, 6000 exact quadratures: smallest true-low",worst)
def haar(n):
    z=(rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3))); q,r=np.linalg.qr(z); d=np.einsum('nii->ni',r); q=q*(d/abs(d))[:,None,:]
    return q/np.linalg.det(q)[:,None,None]**(1/3)
om=np.exp(2j*np.pi/3)
def val(U,C,S,beta,a,b,mu):
    tau=np.sum(abs(S)**2)/3; w=np.exp(beta/3*np.einsum('nij,ij->n',U,S.conj()).real); M=np.eye(3)+U@C; D=np.linalg.det(M); f=abs(D)**2; G=C@np.linalg.inv(M)
    X=(abs(G)**2).sum((1,2)); h=np.einsum('nij,nji->n',U,G).real
    e=np.linalg.svd(C)[1]**2; nrm=np.prod(1+e)
    return (np.mean(w*f*(X-a*h+b+mu*(tau-6)))-10*mu*np.linalg.svd(np.einsum('n,nij->ij',w*f,U)/len(U))[1].sum())/nrm-float(low(np.sqrt(e),np.angle(np.linalg.det(C)),tau,beta,a,b,mu))
bad=[]
U=haar(4000); U=np.concatenate([U,U*om,U*om**2])
for k in range(1500):
    beta=rng.uniform(.1,.6); C=(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))*np.exp(rng.uniform(-3,1))@np.diag(np.exp(rng.uniform(-2,0,3)*(k%2))); V=haar(6)
    if k%3==0: V=haar(1)@np.array([np.eye(3)]*6)
    p=(C,V.sum(0),beta,.85,.04,.005); bad.append((val(U,*p),p))
bad.sort(key=lambda q:q[0]); U=haar(120000); U=np.concatenate([U,U*om,U*om**2])
ok=worst[0]>-1e-9
for d,p in bad[:5]: print("non-commuting: first %.4f, repeated with 30 times the samples %.4f"%(d,val(U,*p))); ok&=val(U,*p)>-0.02
print("RESULT lower bound","PASS" if ok else "FAIL")
