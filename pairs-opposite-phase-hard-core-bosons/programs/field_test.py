# Var(S^x(v)) <= Var(S^y(v)) for every real v, with fields h_x >= 0 along x: equal times and static susceptibility (Duhamel). Full matrices.
import numpy as np, sys, resource
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 7); M=int(sys.argv[1])
def ops(n):
    X=np.array([[0,.5],[.5,0]]);Y=np.array([[0,.5],[-.5,0]]);P=np.diag([0,1.]); k=lambda A,i:np.kron(np.kron(np.eye(2**i),A),np.eye(2**(n-i-1)))   # Y = i S^y, real
    return [k(X,i) for i in range(n)],[k(Y,i) for i in range(n)],[k(P,i) for i in range(n)]
O={n:ops(n) for n in (2,3,4,5,6)}
def one(n,kind):
    X,Y,N=O[n]; H=np.zeros((2**n,2**n)); tt=0
    for i in range(n):
        h=rng.choice([0,rng.random(),.05,2.]); 
        if kind=='mixed field': h*=rng.choice([1,-1])
        H+=-2*h*X[i]+rng.normal()*rng.choice([0,1,3])*N[i]
        for j in range(i):
            t=rng.choice([0,rng.random(),1.]); r=rng.choice([1,-1,rng.uniform(-1,1)]); 
            if kind=='|V|>2t': r=rng.choice([1,-1])*rng.uniform(1.5,3)
            H+=-2*t*(X[i]@X[j]-Y[i]@Y[j])+2*t*r*(N[i]@N[j])
    w,U=np.linalg.eigh(H); w-=w[0]; be=rng.choice([.3,1,4,40]); p=np.exp(-be*w); p/=p.sum(); d=w[:,None]-w[None,:]
    K=np.where(abs(d)>1e-9,(p[None,:]-p[:,None])/np.where(abs(d)>1e-9,d,1)/be,(p[:,None]+p[None,:])/2)   # Duhamel kernel
    A=[U.T@x@U for x in X]; B=[U.T@y@U for y in Y]; m=np.array([(a.diagonal()*p).sum() for a in A]); E=lambda C,W:np.array([[np.sum(c*c2*W) for c2 in C] for c in C]); S=(p[:,None]+p[None,:])/2
    out=[]
    for W in (S,K):
        cx=E(A,W)-np.outer(m,m); cy=E(B,W)   # S^y_i S^y_j : Y real antisymmetric, S^y = -iY, product sum c_ab c2_ba*(-1) = + c_ab c2_ab
        out.append(np.linalg.eigvalsh(cy-cx)[0]/(abs(cy).max()+1e-300))
    # sharper form, equal times: Var S^y - Var S^x - <S^x><S^x>/m >= 0 on all sites (m=n) and on each pair of sites (m=2)
    sub=[list(range(n))]+[[i,j] for i in range(n) for j in range(i)]; Q=E(B,S)-E(A,S)+np.outer(m,m)
    out.append(min(np.linalg.eigvalsh((Q-np.outer(m,m)/len(s))[np.ix_(s,s)])[0] for s in sub)/(abs(Q).max()+1e-300))
    return out
ok=True
for kind in ('inside','|V|>2t','mixed field'):
    r=np.array([one(int(rng.integers(2,7)),kind) for _ in range(M)]); print('%-12s %d systems, smallest eigenvalue/scale: equal times %.1e (%d below -1e-9), static %.1e (%d below -1e-9), sharper form %.1e (%d below -1e-9)'%(kind,M,r[:,0].min(),(r[:,0]<-1e-9).sum(),r[:,1].min(),(r[:,1]<-1e-9).sum(),r[:,2].min(),(r[:,2]<-1e-9).sum()),flush=True); ok&=(r<-1e-9).sum()==0 if kind=='inside' else (r[:,:2]<-1e-9).any(0).all()
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),'| ALL AS STATED' if ok else '| FAILED'); sys.exit(0 if ok else 1)
