# holes.py  FLOATING POINT, small tori (no statement about large L follows). Holes = hard-core bosons with two orbitals per vertex; their ground state is that of spin 1 at each vertex.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, resource, sys
rng=np.random.default_rng(2); FAIL=[]
def say(ok,txt): print(('ok   ' if ok else 'BAD  ')+txt); FAIL.extend([] if ok else [txt])
def states(V,N):
    out=np.zeros(1,np.int64);cnt=np.zeros(1,np.int8)
    for v in range(V):
        out=np.concatenate([out+n*3**v for n in range(3)]);cnt=np.concatenate([cnt+n for n in range(3)]);k=(cnt<=N)&(cnt+2*(V-v-1)>=N);out,cnt=out[k],cnt[k]
    return np.sort(out)
occ=lambda s,v:(s//3**v)%3
def bonds(L): I=lambda x,y:(x%L)*L+y%L; return [(I(x,y),I(x+1,y),0) for x in range(L) for y in range(L)]+[(I(x,y),I(x,y+1),1) for x in range(L) for y in range(L)]
def H(L,st,u=None):
    I,J,X=[],[],[]
    for c,(v,w,_) in enumerate(bonds(L)):
        j=np.nonzero((occ(st,v)<2)&(occ(st,w)>0))[0];I.append(np.searchsorted(st,st[j]+3**v-3**w).astype(np.int32));J.append(j.astype(np.int32));X.append(np.full(len(j),-2 if u is None else -2*u[c],np.int8))
    M=sp.csr_matrix((np.concatenate(X).astype(np.float32),(np.concatenate(I),np.concatenate(J))),(len(st),)*2); return sl.LinearOperator(M.shape,lambda x:M@x+M.T@x,dtype=float)
def low(st,Mx): e,v=sl.eigsh(Mx,1,which='SA',v0=np.ones(len(st)),ncv=14,tol=1e-9); return e[0],v[:,0]*np.sign(v[:,0].sum())
def S(st,out,v,psi):                                                         # S_v psi, from N to N-1 holes
    k=occ(st,v)>0;r=np.zeros(len(out));np.add.at(r,np.searchsorted(out,st[k]-3**v),2**.5*psi[k]);return r
def run(L,N):
    V=L*L;st=states(V,N);e,psi=low(st,H(L,st));o1=states(V,N-1);o2=states(V,N-2);Sp=[S(st,o1,v,psi) for v in range(V)]
    G=np.array([[a@b for b in Sp] for a in Sp]);n0=G.sum()/V**2;x=np.zeros((2,len(o2)))
    for v,w,d in bonds(L): x[d]+=S(o1,o2,w,Sp[v])/V
    s=((x[0]+x[1])**2).sum();d=((x[0]-x[1])**2).sum();dl=N/(2*V)
    print(f'     L={L}, {N} holes, doping {dl:.3f}: condensate n0 = {n0:.3f} (proved for large L: {.48*dl*(1-dl):.3f}); pairs of holes odd/even under the quarter turn {d/s:.5f}, times V {d/s*V:.3f}')
    return d/s
r4=[run(4,N) for N in (4,5,6)]; r6=run(6,4)
say(max(r4)<.03 and 0<r6<r4[0]/3,'the pairs of holes that change sign under the quarter turn are few, and fewer on the larger torus at the same number of holes')
# no Z2 field lowers the energy of the holes; control: fermions do gain
st=states(16,3);e0,_=low(st,H(4,st));d=[low(st,H(4,st,np.where(rng.random(32)<p,-1,1)))[0]-e0 for p in (.03,.1,.3,.5,.5,.5)];say(min(d)>-1e-7,f'L=4, 3 holes: random Z2 fields cost {min(d):.3f} to {max(d):.3f} t')
def ferm(u): A=np.zeros((16,16)); [A.__setitem__((v,w),A[v,w]-u[c]) or A.__setitem__((w,v),A[w,v]-u[c]) for c,(v,w,_) in enumerate(bonds(4))]; return np.linalg.eigvalsh(A)[:8].sum()
g=min(ferm(np.where(rng.random(32)<.5,-1,1)) for _ in range(200))-ferm(np.ones(32));say(g<-.1,f'CONTROL holes that are fermions, half filling: a Z2 field lowers the energy by {-g:.2f} t')
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print('holes.py:','FAILED' if FAIL else 'all checks passed'); sys.exit(bool(FAIL))
