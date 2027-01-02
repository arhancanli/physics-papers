# rings.py : FLOATING POINT check, no proof: closed-shell fermion ring, L = 6, 8, 10; lowest levels of the sectors next to half filling, order at x = L/2 in each of the two low states
import numpy as np, scipy.sparse.linalg as sl, resource, sys
def hop(L,k):
    st=[m for m in range(1<<L) if bin(m).count("1")==k]; ix={m:i for i,m in enumerate(st)}; M=np.zeros((len(st),)*2)
    for m in st:
        for j in range(L):
            a,b=j,(j+1)%L; cl=(-1)**(k-1) if b==0 else 1
            for x,y in ((a,b),(b,a)):
                if m>>y&1 and not m>>x&1:
                    s=(-1)**bin(m&((1<<y)-1)).count("1"); m2=m^(1<<y); s*=(-1)**bin(m2&((1<<x)-1)).count("1"); M[ix[m2|1<<x],ix[m]]-=cl*s
    return np.array(st),M
H={}
def sector(L,na,nd,U,V,k):
    for n in (na,nd):
        if (L,n) not in H: H[L,n]=hop(L,n)
    (sa,A),(sd,B)=H[L,na],H[L,nd]; bit=lambda s:np.array([(s>>j)&1 for j in range(L)],float)
    a,d=bit(sa),bit(sd); q=[a[j][:,None]+d[j][None,:]-1 for j in range(L)]
    D=sum(U*(a[j][:,None]-.5)*(d[j][None,:]-.5)+V*q[j]*q[(j+1)%L] for j in range(L)); sh=D.shape; n=D.size
    f=lambda x:(lambda X:(A@X+X@B.T+D*X).ravel())(x.reshape(sh))
    if n<60: w,v=np.linalg.eigh(np.array([f(e) for e in np.eye(n)]).T)
    else:
        w,v=sl.eigsh(sl.LinearOperator((n,n),matvec=f,dtype=float),k=k,which="SA",tol=1e-10,v0=np.random.default_rng(1).standard_normal(n)); o=np.argsort(w); w,v=w[o],v[:,o]
    return w,v,q
pts=[(0,4),(1,4.5),(2,5),(8,8),(20,14),(100,54),(-4,4),(-20,4),(0,6),(4,10)]
print("   U    V  L  E1-E0    gap:half-filled  S_z=1  one added  two added | order L/2: state 0, state 1")
bad=0
for U,V in pts:
    for L in (6,8,10):
        h=L//2; w,v,q=sector(L,h,h,U,V,5); e0=w[0]; g=w[2]-e0
        o=[(-1)**h*float((v[:,i]**2)@(q[0]*q[h]).ravel()) for i in (0,1)]
        s=sector(L,h+1,h-1,U,V,2)[0][0]-e0; c=sector(L,h+1,h,U,V,2)[0][0]-e0; p=sector(L,h+1,h+1,U,V,2)[0][0]-e0
        bad+=min(g,s,c,p)<0.3 or sum(o)/2<0.469; print("%5g %4g %2d %.2e  %8.4f %8.4f %8.4f %8.4f | %.4f %.4f"%(U,V,L,w[1]-w[0],g,s,c,p,o[0],o[1]),flush=True)
print("RESULT rings","OK" if not bad else "FAILED","points below the proved floors:",bad,"peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
