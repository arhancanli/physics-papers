# Doubled Fibonacci model, second program: B_p from the Levin-Wen product formula (cond-mat/0404617, eq. 17) with their F-table, not from the
# G-formula of Appendix A. Tori via the allowed label configurations; Pauli counts by a Walsh transform.
import os
for v in ("OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[v]="4"
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools as it, math, collections
phi=(1+5**.5)/2; d=[1,phi]; D2=1+phi**2
ok=lambda a,b,c: a+b+c!=1
def Fsym(sign):
    F={}
    for i,j,m,k,l,n in it.product((0,1),repeat=6):       # F^{ijm}_{kln}: triangles ijm, klm, inl(j..), kjn
        if not (ok(i,j,m) and ok(k,l,m) and ok(i,n,l) and ok(k,j,n)): v=0.
        elif i==j==k==l==1: v={(0,0):1/phi,(0,1):phi**-.5,(1,0):phi**-.5,(1,1):sign/phi}[m,n]
        else: v=1.
        F[i,j,m,k,l,n]=v
    return F
def hexB(sign=-1,sweight=None):
    """dict: legs -> 64x64 matrix on inner labels; legs i sits between inner edges i-1 and i"""
    F=Fsym(sign); w=sweight or [1/D2,phi/D2]; out={}
    for L in it.product((0,1),repeat=6):
        A=np.zeros((64,64)); good=[e for e in it.product((0,1),repeat=6) if all(ok(L[i],e[i-1],e[i]) for i in range(6))]
        for e in good:
            for f in good:
                t=0.
                for s in (0,1):
                    x=w[s]
                    for i in range(6): x*=F[L[i],e[i],e[i-1],s,f[i-1],f[i]]     # F^{a l g}_{s g' l'}
                    t+=x
                A[sum(b<<i for i,b in enumerate(f)),sum(b<<i for i,b in enumerate(e))]=t
        out[L]=A
    return out
def torus(L1,L2):
    E=lambda t,x,y:3*((x%L1)+L1*(y%L2))+t
    hexes=[]
    for x in range(L1):
        for y in range(L2):
            inner=[E(0,x,y),E(1,x+1,y),E(2,x+1,y),E(0,x+1,y-1),E(1,x+1,y-1),E(2,x,y)]     # cyclic
            legs=[E(1,x,y),E(2,x,y+1),E(0,x+1,y),E(1,x+2,y-1),E(2,x+1,y-1),E(0,x,y-1)]    # leg i between inner i-1 and i
            hexes.append((legs,inner))
    verts=[(E(0,x,y),E(1,x,y),E(2,x,y)) for x in range(L1) for y in range(L2)]+[(E(0,x,y),E(1,x+1,y),E(2,x,y+1)) for x in range(L1) for y in range(L2)]
    n=3*L1*L2; c=np.zeros(1,dtype=np.int64); done=set()
    for q in range(n):
        c=np.concatenate([c,c|(1<<q)]); done.add(q)
        for v in verts:
            if q==max(v): c=c[(sum((c>>a)&1 for a in v))!=1]
    return n,hexes,verts,np.sort(c)
def Bsparse(h,c,B):
    legs,inner=h; N=len(c); R=[];C=[];V=[]
    lk=sum(((c>>q)&1)<<i for i,q in enumerate(legs)); ik=sum(((c>>q)&1)<<i for i,q in enumerate(inner)); mask=~sum(1<<q for q in inner); base=c&mask
    put=np.array([sum(((f>>i)&1)<<q for i,q in enumerate(inner)) for f in range(64)])
    T=np.zeros((64,64,64))
    for L,A in B.items(): T[sum(b<<i for i,b in enumerate(L))]=A
    for f in range(64):
        v=T[lk,f,ik]; nz=np.nonzero(v)[0]
        if len(nz): R.append(np.searchsorted(c,base[nz]|put[f])); C.append(nz); V.append(v[nz])
    return sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(N,N))
def tests():
    B=hexB(); A=max(abs(x-x.T).max() for x in B.values()); P=max(abs(x@x-x).max() for x in B.values()); print(f"one hexagon, 64 leg patterns: symmetric {A:.1e}, projector {P:.1e}")
    for nm,Bw in (("WRONG sign of F_tautau",hexB(+1)),("WRONG weights 1/2,1/2",hexB(-1,[.5,.5]))):
        print(nm,": |B^2-B| =",round(max(abs(x@x-x).max() for x in Bw.values()),4))
    for L1,L2 in ((2,2),(3,2),(3,3)):
        n,hx,vs,c=torus(L1,L2); Bs=[Bsparse(h,c,B) for h in hx]
        dimf=(1+phi**2)**(L1*L2)+(1+phi**-2)**(L1*L2)
        cm=max(abs((Bs[i]@Bs[j]-Bs[j]@Bs[i])).max() for i in range(len(Bs)) for j in range(i))
        print(f"torus {L1}x{L2}: {n} edges, {len(c)} allowed labelings (Verlinde {dimf:.3f}); max |[B_p,B_q]| {cm:.1e}; ",end="")
        if len(c)<3000:
            Q=np.eye(len(c))
            for b in Bs: Q=b@Q
            print(f"trace of product {np.trace(Q):.10f}")
            w=np.linalg.eigvalsh(sp.identity(len(c)).toarray()*len(Bs)-sum(Bs).toarray()); print("   lowest levels of sum(1-B):",np.round(w[:6],8))
        else:
            H=len(Bs)*sp.identity(len(c),format='csr')-sum(Bs)
            w,G=sl.eigsh(H,k=7,which='SA',tol=1e-10); o=np.argsort(w); w=w[o]; G=G[:,o]
            print("lowest levels",np.round(w,8))
            G=np.linalg.qr(G[:,:4])[0]
            rng=np.random.default_rng(5); wr=0
            def dev(X):
                M=G.T@(X(G)); return abs(M-np.trace(M)/4*np.eye(4)).max(),np.trace(M)/4
            occ=lambda q:((c>>q)&1)[:,None]
            print("   n_e: scalar",[f"{x:.10f}" for x in dev(lambda v:occ(0)*v)]," expected phi^2/(1+phi^2) =",round(phi**2/D2,10))
            print("   n_e n_f neighbours:",[f"{x:.2e}" for x in dev(lambda v:occ(0)*occ(1)*v)])
            q=hx[0][0]+hx[0][1]; key=sum(((c>>a)&1)<<i for i,a in enumerate(q)); f1,f2=rng.normal(size=4096),rng.normal(size=4096)
            print("   random f(12 edges) B_p g(12 edges):",[f"{x:.2e}" for x in dev(lambda v:f1[key][:,None]*(Bs[0]@(f2[key][:,None]*v)))])
            loop=[3*(x)+0 for x in range(L1)]+[3*x+1 for x in range(L1)]     # occupation along a non-contractible zigzag
            par=np.prod([1-2*((c>>a)&1) for a in loop],axis=0)[:,None]
            print("   WRONG (non-contractible loop operator, must not be scalar):",[f"{x:.2e}" for x in dev(lambda v:par*v)])
def counts():
    B=hexB(); M=np.zeros((4096,4096))
    for L,A in B.items():
        l=sum(b<<i for i,b in enumerate(L)); M[np.ix_(np.arange(64)+64*l,np.arange(64)+64*l)]=A
    z=np.arange(4096); T=np.stack([M[z^x,z] for x in range(4096)])       # X^x diag(T_x)
    for q in range(12):
        T=T.reshape(4096,-1,2,1<<q); T=np.stack([T[:,:,0]+T[:,:,1],T[:,:,0]-T[:,:,1]],axis=2)
    T=T.reshape(4096,4096)/4096; X,Z=np.nonzero(abs(T)>1e-12); pc=np.array([bin(i).count('1') for i in range(4096)])
    y=pc[X&Z]; w=pc[X|Z]; print("Pauli strings of B_p:",len(X),"by number of Y:",dict(collections.Counter(y.tolist())),"max weight",w.max(),"smallest |coeff|",f"{abs(T[X,Z]).min():.2e}")
    med=int((y>0).sum()); free=[(a,b) for a,b in zip(X[y==0],Z[y==0])]
    le=[pc[a|b] for a,b in free if a|b]; ly=[]
    for a,b in zip(X[y>0],Z[y>0]): m=a&b; ly+=[pc[m]+1, pc[a|b]+1]   # X_a X^{2r} ; X_a Z^{2r} A
    bal=le+[x for a,b in zip(X[y>0],Z[y>0]) for m,w1 in [(pc[a&b],pc[a|b])] for x in (m+(w1-m)//2+1,m+(w1-m)-(w1-m)//2+1)]+[3,3]
    print("balanced split X^{2r}A1 | Z^{2r}A2 plus two vertex strings: strings",len(bal),"longest",max(bal),"averaged",sum(2**(l+l%2-2) for l in bal if l>=3))
    al=le+ly; print("for comparison, the unbalanced split X^{2r} | Z^{2r}A:",end=" "); print("mediators for Y-removal",med,"; Y-free strings afterwards (without identity)",len(al),"longest",max(al))
    s=sum(2**(l+l%2-2) for l in al if l>=3); print("sign-averaged mediators (strings of length >=3, one hexagon, no merging):",s)
    print("spins per cell 4(3+Y-mediators+averaged) =",4*(3+med+s))
if __name__=="__main__": tests(); counts()
