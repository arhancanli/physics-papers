# Numerical phase boundary for the figure: floating point, not certified, no part of any proof.
# Crossing in g of the scaled lowest excitation M*(E_odd-E_even) of dual rings with M and M+2 spins, H = -sum sx - g sum ss' + lam sum ss''.
import numpy as np, scipy.sparse.linalg as sla
def gap(M,g,lam):
    n=1<<(M-1); x=np.arange(n); s=[1.-2*((x>>i)&1) for i in range(M-1)]+[np.ones(n)]                # last spin fixed to +, flip parity p
    d=sum(-g*s[i]*s[(i+1)%M]+lam*s[i]*s[(i+2)%M] for i in range(M)); e=[]
    for p in (1,-1):
        def f(v):
            v=v.ravel(); w=d*v-p*v[::-1]
            for i in range(M-1): w-=v.reshape(-1,2,1<<i)[:,::-1].ravel()
            return w
        e.append(sla.eigsh(sla.LinearOperator((n,n),matvec=f,dtype=float),k=1,which='SA',tol=1e-11,return_eigenvectors=False)[0])
    return e[1]-e[0]
def cross(M,lam,a,b):
    F=lambda g:(M+2)*gap(M+2,g,lam)-M*gap(M,g,lam); fa=F(a)
    for _ in range(16):
        m=(a+b)/2
        if (F(m)>0)==(fa>0): a=m
        else: b=m
    return (a+b)/2
for U in (-3.2,-2.8,-2.4,-2,-1.6,-1.2,-.8,-.4,0,.4,.8,1.2,1.6,2,2.4,2.8):
    lam=U/4; c=1+4*U/(3*np.pi); lo,hi=(.9*c,1.5*c) if U>=0 else (.6*c,1.02)
    if U<-1.5: lo,hi=0.,.6
    print('U/t=%.1f  |mu|/2t: sizes 8/10 %.4f, sizes 10/12 %.4f, first order %.4f'%(U,cross(8,lam,lo,hi),cross(10,lam,lo,hi),c),flush=True)
print('RESULT figure_data OK')
