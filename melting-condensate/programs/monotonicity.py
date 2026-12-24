# Floating-point search behind Section 8: is <S1_x> an increasing function of every coupling and every field? No: for a strong coupling and a moderate field
# the derivative with respect to the coupling can be negative, for equal and for unequal fields. The derivatives with respect to the fields are shown too.
import numpy as np, itertools, math, sys
rng=np.random.default_rng(5); s3=math.sqrt(3); found=0
for vac,n,trials in ((0,2,300),(2,2,300),(0,3,120)):
    d=4+vac; Sp=np.zeros((d,d)); Sp[1,0]=Sp[3,2]=s3; Sp[2,1]=2
    def site(A,i):
        r=np.eye(1)
        for j in range(n): r=np.kron(r,A if j==i else np.eye(d))
        return r
    P=[site(Sp,i) for i in range(n)]; X=[.5*(p+p.T) for p in P]; pr=list(itertools.combinations(range(n),2)); B=[.5*(P[i]@P[j].T+P[i].T@P[j]) for i,j in pr]
    worst={(e,k):(9.,) for e in ('equal','unequal') for k in ('coupling','field')}
    for t in range(trials):
        e='unequal' if t%2 else 'equal'; K=np.exp(rng.uniform(-3,1.7,len(pr))) if t%2 else np.full(len(pr),np.exp(rng.uniform(-3,1.7)))
        h=np.exp(rng.uniform(-3,1,n))*(rng.random(n)<.5) if t%2 else np.full(n,np.exp(rng.uniform(-3,1)))
        l,V=np.linalg.eigh(sum(k*b for k,b in zip(K,B))+sum(a*x for a,x in zip(h,X))); l-=l.max(); w=np.exp(l); w/=w.sum(); de=l[:,None]-l[None,:]
        with np.errstate(all='ignore'): D=np.where(abs(de)>1e-9,(w[:,None]-w[None,:])/de,w[:,None])
        T=lambda A:V.T@A@V; Xt=[T(x) for x in X]; Bt=[T(b) for b in B]
        for i,A in enumerate(Xt):
            for k,Cs in (('coupling',Bt),('field',Xt)):
                for C in Cs:
                    v=(D*A*C).sum()-(w*np.diag(A)).sum()*(w*np.diag(C)).sum()
                    if v<worst[(e,k)][0]: worst[(e,k)]=(v,'site',i,'couplings',K.round(3).tolist(),'fields',h.round(3).tolist())
    for q,r in worst.items(): print('SU(3)' if vac else 'U(3)','sites',n,'%s couplings and fields, smallest derivative with respect to a %s: %.4f'%(q[0],q[1],r[0]),*r[1:],flush=True)
    found+=worst[('equal','coupling')][0]<-1e-3
print('RESULT monotonicity: a negative derivative was found' if found else 'RESULT monotonicity: none found')
