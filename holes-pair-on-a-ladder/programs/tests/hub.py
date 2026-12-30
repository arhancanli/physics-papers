"""Binding on rings of 4 (and 6) rungs: t-J, t-J plus three-site term, Hubbard ladder with U = 4/J_l (numbers only; Table 2). usage: python3 hub.py 6"""
import sys; from own import *; import itertools
def tj3(L,h,P):
    tl,tp,Jl,Jp=P; s=Sec(2*L,h,h%2); H=ham(s,lad(L,tl,tp,Jl,Jp,ring=True)); nb={i:{} for i in range(2*L)}
    for i,j,t,J in lad(L,tl,tp,Jl,Jp,ring=True): nb[i][j]=t;nb[j][i]=t
    if h==0: return low(H)
    # second-order term: -(t1 t2/U)[ c+_{i s} n_{j,-s} c_{k s} - c+_{i s} c+_{j,-s} c_{j s} c_{k,-s} ], i,k neighbours of j, i != k ; J = 4 t^2/U
    U=4*tl*tl/Jl; R=[];C=[];V=[]
    f=lambda occ,x:(occ>>x)&1
    for j in range(2*L):
        for i,k in itertools.permutations(nb[j],2):
            a=nb[j][i]*nb[j][k]/U
            k0=np.nonzero((f(s.occ,i)==0)&(f(s.occ,j)==1)&(f(s.occ,k)==1)&(f(s.up,j)!=f(s.up,k)))[0]
            if not len(k0): continue
            occ=s.occ[k0]; up=s.up[k0]; o2=occ^(1<<i)^(1<<k); lo,hi=min(i,k),max(i,k); btw=((1<<hi)-1)&~((1<<(lo+1))-1); sg=1-2*(pop(occ&btw)&1); sk=f(up,k)   # moving an electron k -> i past the electrons between
            u1=(up&~(1<<k))|(sk<<i); R.append(s.ix(o2,u1));C.append(k0);V.append(-a*sg)
            # spin of j ends on i, spin of k ends on j: same path, spins of i and j exchanged; sign of the exchange term: -(-)*(-1) = opposite spin state
            sj=1-sk; u2=(up&~(1<<k)&~(1<<j))|(sj<<i)|(sk<<j); R.append(s.ix(o2,u2));C.append(k0);V.append(a*sg)
    return low(H+sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(s.d,s.d)))
def hub(L,h,P):
    tl,tp,Jl,_=P; U=4*tl*tl/Jl; n=2*L; N=n-h; nu=(N+1)//2; nd=N-nu
    def spin(m):
        st=np.array([x for x in range(1<<n) if bin(x).count('1')==m],dtype=np.int64); R=[];C=[];V=[]
        for i,j,t,J in lad(L,tl,tp,0,0,ring=True):
            k=np.nonzero(((st>>i)^(st>>j))&1)[0]; lo,hi=min(i,j),max(i,j); btw=((1<<hi)-1)&~((1<<(lo+1))-1); R.append(np.searchsorted(st,st[k]^(1<<i)^(1<<j)));C.append(k);V.append(-t*(1.-2*(pop(st[k]&btw)&1)))
        return st,sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(len(st),)*2)
    a,Ta=spin(nu); b,Tb=spin(nd); D=np.array([[0]]) ; D=U*pop((a[:,None]&b[None,:]).ravel()).reshape(len(a),len(b))
    from scipy.sparse.linalg import LinearOperator
    f=lambda v:(Ta@v.reshape(D.shape)+(Tb@v.reshape(D.shape).T).T+D*v.reshape(D.shape)).ravel()
    return float(eigsh(LinearOperator((D.size,)*2,matvec=f,dtype=float),k=1,which='SA',tol=1e-9,return_eigenvectors=False,ncv=12)[0])
if __name__=="__main__":
    for L in map(int,sys.argv[1].split(",")):
        for q,P in {"B U8":(1,1,.5,.5),"C 1.1 U8":(1,1.1,.5,.605),"C 1.4 U8":(1,1.4,.5,.98),"C 1.4 U10":(1,1.4,.4,.784),"C 1.2 U8":(1,1.2,.5,.72),"C 1.2 U10":(1,1.2,.4,.576),"far U80":(1,1.4,.05,.098),"A.40 (tr=1)":(1,1,.4,.8)}.items():
            r=[]
            for f in ((lambda h:Emin(L,h,P)),(lambda h:tj3(L,h,P)),(lambda h:hub(L,h,P))): E=[f(h) for h in (0,1,2)]; r.append("%.4f"%(2*E[1]-E[0]-E[2]))
            print("L",L,q,"binding t-J",r[0],"with three-site term",r[1],"Hubbard",r[2],flush=True)
