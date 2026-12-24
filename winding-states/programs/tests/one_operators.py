# Lemma 4.1 (one slab) and the twist inequality used in Lemma 4.3, as operator inequalities on rings of 4 and 6 rotors (cross-section one site):
# exact diagonalisation in the charge basis, total charge 0, 1, 2. Controls: half of the cost must be refused somewhere.
import numpy as np, itertools, sys, resource
import scipy.sparse as sp, scipy.sparse.linalg as sl
def basis(M,nm,Q):
    st=[s for s in itertools.product(range(-nm,nm+1),repeat=M) if sum(s)==Q]
    return st,{s:i for i,s in enumerate(st)}
def hop(st,ix,x,y):   # e^{i(th_x - th_y)}
    r=[];c=[]
    for i,s in enumerate(st):
        t=list(s);t[x]+=1;t[y]-=1;j=ix.get(tuple(t))
        if j is not None:r.append(j);c.append(i)
    return sp.csr_matrix((np.ones(len(r)),(r,c)),shape=(len(st),)*2)
def low(A): return sl.eigsh(A,k=1,which='SA',tol=1e-10,maxiter=20000)[0][0]
worst=9;worst2=9;ctl=9;ctl2=9
for M,ls,nm in ((4,(2,3),5),(6,(2,3),3)):
    D=lambda p:2-2*np.cos(p)
    P=2*np.pi*np.arange(1,M)/M
    IM=np.sum(D(P)**-.5)/M
    secs=[]
    for Q in (0,1,2):
        st,ix=basis(M,nm,Q)
        h={(x,y):hop(st,ix,x,y) for x in range(M) for y in range(M) if x!=y}
        n2=sp.diags([float(sum(a*a for a in s)) for s in st])
        secs.append((h,n2))
    for UJ in (.2,1.,3.,8.):
        J=1.;U=UJ;r=U/2
        Hs=[U/2*n2-J/2*sum(h[x,(x+1)%M]+h[(x+1)%M,x] for x in range(M)) for h,n2 in secs]
        E=min(low(H) for H in Hs)
        for l in ls:
            lam=4*np.sin(np.pi/(2*l))**2
            for t,mu in ((.2,.1),(.5,.3),(1.,1.),(1.,4.),(.7,20.)):
                for f in (1,.5):
                    for (h,n2),H in zip(secs,Hs):
                        one=sp.identity(H.shape[0])
                        a2=one/l+sum(h[x,y] for x in range(l) for y in range(l) if x!=y)/l**2
                        g=J*t*mu*lam*l*((1-t/2)/(1+mu)*(one-a2)-f*np.sqrt(r)*IM*one)
                        v=low(H-g)-E
                        if f==1: worst=min(worst,v)
                        else: ctl=min(ctl,v)
            F=(np.sin(l*P/2)/(l*np.sin(P/2)))**2
            C=np.sum(D(P)**.5*(1-np.sqrt(np.maximum(1-F,0))))
            for f in (1,.5):
                for (h,n2),H in zip(secs,Hs):
                    one=sp.identity(H.shape[0])
                    W=sum(2*one-h[j,(j+l)%M]-h[(j+l)%M,j] for j in range(M))/l**2
                    v=low(H-J/2*W)-E+f*J*np.sqrt(r)*C
                    if f==1: worst2=min(worst2,v)
                    else: ctl2=min(ctl2,v)
    print(M,'slab min slack %.5f (control cost/2: %.5f)  twist min slack %.5f (control %.5f)'%(worst,ctl,worst2,ctl2),flush=True)
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>600e6: sys.exit('MEMORY')
print('RESULT','PASS' if worst>-1e-8 and worst2>-1e-8 and ctl<-1e-6 and ctl2<-1e-6 else 'CHECK',worst,worst2,ctl,ctl2)
