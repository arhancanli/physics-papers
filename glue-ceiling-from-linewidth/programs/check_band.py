# Theorem 1 on random models: a few states k with energies xi_k, random symmetric couplings to two bosons, complex pairing shares |s| <= 1, a repulsive instantaneous part,
# self-consistent normal state with its real part (T = 1, sums over |n| < M: the theorem holds for the truncated sums as they stand). The coupling is tuned so that the largest
# eigenvalue of the gap equation is exactly 1. Then max_{k,n} S_k(n) >= 1 must hold for EVERY weight p. Controls: pairing 1.3 times the damping coupling; an instantaneous attraction.
import numpy as np, sys
PI=np.pi; M=20; n=np.arange(-M,M); w=(2*n+1)*PI; s=np.sign(w); d=abs(n[:,None]-n[None]); aw=abs(w); P=[aw**-a*(1+(aw/b)**2)**-c for a,b,c in ((0,1e9,0),(.5,1e9,0),(1,1e9,0),(1.5,1e9,0),(2,1e9,0),(1,20,.5),(1,8,.5),(.5,8,1))]
def model(r,K):
    O=np.exp(r.uniform(-.5,3.5,2)); a=r.exponential(1,(2,K,K))*(r.random((2,K,K))<.8); a=a+a.transpose(0,2,1); xi=r.uniform(-1,1,K)*np.exp(r.uniform(-1,3.5)); l=2*O[:,None,None]/(O[:,None,None]**2+(2*PI*d)**2); kind=r.integers(3); e=r.choice([-1.,1.],K)
    if kind==0: sh=np.stack([np.outer(e,e)]*2)+0j
    else: z=r.random((2,K,K))*np.exp(2j*PI*r.random((2,K,K))); z=np.triu(z,1); sh=z+z.conj().transpose(0,2,1)+np.stack([np.diag(r.uniform(-1,1,K))]*2)
    B=r.normal(size=(K,K)); return dict(lam=np.einsum('bij,bnm->inm j'.replace(' ',''),a,l),ls=np.einsum('bij,bnm->inmj',a*sh,l),xi=xi,U=(B@B.T)*r.choice([0,0,.3]),K=K)
def solve(m,h,share=1.,att=0.):
    K=m['K']; lamk=h*m['lam'].reshape(K*2*M,2*M*K); Sg=np.zeros((K,2*M),complex)
    for it in range(400):
        G=1/(1j*w-m['xi'][:,None]-Sg); new=(lamk@G.T.reshape(-1)).reshape(K,2*M)
        if abs(new-Sg).max()<1e-9: break
        Sg=.5*Sg+.5*new
    G=1/(1j*w-m['xi'][:,None]-Sg); A=-s*G.imag; sg=-s*Sg.imag; th=(abs(n+.5)<4)*1.; U=np.einsum('ij,n,m->inmj',m['U']-att*np.ones((K,K)),th,th); Q=(share*h*m['ls']-U).transpose(0,1,3,2).reshape(K*2*M,K*2*M)
    D=np.sqrt(A/(aw+sg)).reshape(-1); ev=np.linalg.eigvalsh(D[:,None]*Q*D)[-1]; L=h*m['lam']*A.T[None,None]; L=L.sum(3); id_=abs((L*(s[:,None]*s[None])[None]).sum(2)-sg).max(); S=[((L*(p[None]/p[:,None]-s[:,None]*s[None])[None]).sum(2)/aw).max() for p in P]; return ev,min(S),id_,it
def critical(m,**k):
    lo,hi=0.,.05
    while solve(m,hi,**k)[0]<1:
        lo=hi; hi*=2
        if hi>2e3: return None
    for _ in range(18):
        c=(lo+hi)/2; lo,hi=(c,hi) if solve(m,c,**k)[0]<1 else (lo,c)
    return solve(m,hi,**k)
if __name__=='__main__':
    R=int(sys.argv[1]) if len(sys.argv)>1 else 120; r=np.random.default_rng(7); out={}
    for name,k in (('theorem',{}),('control pairing 1.3',dict(share=1.3)),('control instantaneous attraction',dict(att=3.))):
        v=[];idm=0
        for i in range(R if not k else R//3):
            m=model(r,int(r.integers(2,5))); z=critical(m,**k)
            if z and z[3]<399: v.append(z[1]); idm=max(idm,z[2])
        v=np.array(v); out[name]=(v<1-1e-6).sum(); print('%-34s models at their transition %d   smallest max S over eight weights %.4f   below 1: %d   identity (1) error %.0e'%(name,len(v),v.min(),(v<1-1e-6).sum(),idm),flush=True)
    ok=out['theorem']==0 and out['control pairing 1.3']>0 and out['control instantaneous attraction']>0; print('check_band:', 'PASS' if ok else 'FAIL'); sys.exit(not ok)
