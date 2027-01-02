#!/usr/bin/env python3
"""Floating point tests with the pairs of the crystal as spins 1/2 (second order in lambda, unit lambda^2 J_0). usage: spins.py stokes|sheet|slab
H(A) = sum_b -(1/2)(e^{2iA_b}S+_x S-_y + h.c.) + al S3S3 + sum_x d_x S3_x, S3 total 0, 4 x 4 cells (direction 1 x direction 2)."""
import numpy as np, sys, itertools, resource, time
import scipy.sparse as sp, scipy.sparse.linalg as sl
from scipy.optimize import minimize
t0=time.time(); rng=np.random.default_rng(5)
def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
N=4; idx=lambda i,j:(i%N)*N+j%N
cf=np.array([c for c in range(1<<16) if bin(c).count('1')==8]); pos=-np.ones(1<<16,int); pos[cf]=np.arange(len(cf)); up=((cf[:,None]>>np.arange(16))&1)
eps=np.array([(-1)**(i+j) for i in range(N) for j in range(N)])
class Mag:
    def __init__(s,al,d,open1=False):
        s.b=[(idx(i,j),idx(i+1,j),1,i) for i in range(N-open1) for j in range(N)]+[(idx(i,j),idx(i,j+1),2,i) for i in range(N) for j in range(N)]
        s3=up-.5; s.diag=sum(al*s3[:,x]*s3[:,y] for x,y,_,_ in s.b)+s3@d; s.h=[]
        for x,y,_,_ in s.b:
            k=np.where((up[:,y]==1)&(up[:,x]==0))[0]; s.h.append((pos[cf[k]^(1<<x)^(1<<y)],k))      # S+_x S-_y
    def H(s,A):
        r=np.concatenate([h[0] for h in s.h]); c=np.concatenate([h[1] for h in s.h]); v=np.concatenate([np.full(len(h[0]),-.5*np.exp(2j*a)) for h,a in zip(s.h,A)])
        M=sp.csr_matrix((v,(r,c)),shape=(len(cf),)*2); return M+M.conj().T+sp.diags(s.diag)
    def E(s,A,cur=False,v0=None):
        w,v=sl.eigsh(s.H(A),k=1,which='SA',tol=1e-10,v0=v0); v=v[:,0]
        if not cur: return w[0]
        return w[0],np.array([2*np.real(-.5*2j*np.exp(2j*a)*np.vdot(v[h[0]],v[h[1]])) for h,a in zip(s.h,A)]),v
def stokes():
    worst=[0,0]
    for t in range(200000):
        m=rng.integers(1,4); w=rng.normal(size=(4,m))+1j*rng.normal(size=(4,m)); 
        if t%2: w=w[:1]+rng.choice([.05,.3,1.])*w
        w/=np.linalg.norm(w,axis=1)[:,None]; be=rng.choice([.1,1.,7.])*rng.normal(); W=[*w,np.exp(1j*be)*w[0]]
        J=sum(np.vdot(W[i],W[i+1]).imag for i in range(4)); D=sum(np.linalg.norm(W[i+1]-W[i])**2 for i in range(4))
        worst[0]=max(worst[0],abs(J-be)/(2*D+be*be)); worst[1]=max(worst[1],abs(J-be)/(.1*D+be*be))
    print("stokes: |sum J - beta| / (2 sum|d|^2 + beta^2): largest %.3f (must be <= 1); control with 0.1 in the place of 2: %.3f (must be > 1)"%tuple(worst))
def sheet():
    # layers 0..3 in direction 1; A = a_i on the bonds of direction 2 in layer i; b_i = a_{i+1}-a_i; applied field +H,+H,-H,-H
    sg=np.array([1,1,-1,-1.])
    for name,al,det in (("crystal, al=.8266",.8266,0.),("control: detuned by 4",.8266,4.),("control: al=6",6.,0.)):
        M=Mag(al,det*eps); z=np.zeros(len(M.b)); e0,_,v0=M.E(z,True); lay=np.array([i if d==2 else -1 for _,_,d,i in M.b])
        hop=np.mean([np.vdot(v0[h[0]],v0[h[1]]).real for h,l in zip(M.h,lay) if l>=0])                               # <(1/2)(S+S- + h.c.)>
        D=lambda a:M.E(np.where(lay>=0,a[lay],0.),True,v0)
        for ga in (.3,3.):
            m2=4*hop*ga; out=[]
            Q=np.zeros((4,4)); 
            for i in range(4): e=np.zeros(4); e[(i+1)%4]+=1; e[i]-=1; Q+=np.outer(e,e)
            s=np.zeros(4)
            for i in range(4): s[(i+1)%4]+=sg[i]; s[i]-=sg[i]
            for Hf in (.02,.1,.3):
                H=Hf*ga; lon=H*H/(2*ga)*4*s@np.linalg.solve(Q+m2*np.eye(4),s); vac=H*H/(2*ga)*16
                def f(a):
                    e,c,_=D(a); g=np.array([c[lay==i].sum() for i in range(4)]); return e-e0-4/ga*(H*s@a-.5*a@Q@a), g-4/ga*(H*s-Q@a)
                best=max(-minimize(f,x0,jac=True,method='BFGS',options=dict(gtol=1e-7,maxiter=40)).fun for x0 in (H*np.linalg.solve(Q+m2*np.eye(4),s),H*np.linalg.lstsq(Q,s,rcond=None)[0]))
                out.append("H=%.3f: gain/London gain %.3f, gain/vacuum gain %.3f"%(H,best/lon,best/vac))
            print("%s (hop %.3f, g^2lam^2J0=%.1f): %s [%d s, %d MB]"%(name,hop,ga,"; ".join(out),time.time()-t0,mem()),flush=True)
def slab():
    # four layers, open in direction 1. Surface layers have fewer neighbours: level shift c*(4-deg)*eps_x, c = c_1/J_0 = -.139
    for name,al,c in (("crystal",.8266,-.139),("surface not detuned",.8266,0.),("control: al=6",6.,-.139),("control: bulk detuned by 4",.8266,None)):
        d=np.array([(c*(4-(3 if i in(0,3) else 4)) if c is not None else 4.)*eps[idx(i,j)] for i in range(N) for j in range(N)]); M=Mag(al,d,True); e0=M.E(np.zeros(len(M.b))); r=[];q=[]
        for k in (1,2,4,8):                                                                  # A_2 = layer * phi; flux of the slab = 3*4*phi
            phi=np.pi/2/16*k; A=np.array([phi*(i-1.5) if dd==2 else 0. for _,_,dd,i in M.b]); r.append(M.E(A)-e0)
        R=[]
        for t in range(6):
            A=rng.normal(size=len(M.b))*.2; x=M.E(A)-e0; R.append((M.E(2*A)-e0)/(4*x)); R.append((M.E(3*A)-e0)/(9*x))
        print("%-28s price of 1,2,4,8 units of flux: %s; D(kA)/k^2D(A), k=2,3, six random fields: largest %.3f [%d s, %d MB]"%(name," ".join("%.4f"%x for x in r),max(R),time.time()-t0,mem()),flush=True)
dict(stokes=stokes,sheet=sheet,slab=slab)[sys.argv[1]](); print("peak %d MB%s"%(mem()," STOP" if mem()>280 else ""))
