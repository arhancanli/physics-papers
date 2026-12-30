# the spin model (1.3) in its full space (4 states per site) against free fermions with the parity rule (4.2); written separately from spin_levels.py.
# usage: python3 full_space.py L1 L2 NUMBER_OF_CLASSES
import numpy as np, scipy.sparse as sp, sys, itertools, time
s0=np.eye(2);sx=np.array([[0,1],[1,0]],complex);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1.,-1]).astype(complex)
G=[None,np.kron(sx,sx),np.kron(sx,sy),np.kron(sx,sz),np.kron(sy,s0),np.kron(sz,s0)]
r2=np.sqrt(2)
num={'R':1,'L':2,'U':3,'D':4}
def pair(a,b): # even product of two site Majoranas on the physical C^4
    if a==b: return np.eye(4,dtype=complex)
    if a in num and b in num: return G[num[a]]@G[num[b]]
    if b=='d' and a in num: return -1j*G[num[a]]
    if a=='d': return -pair(b,a)
    if b=='c' and a in num: return G[num[a]]@G[5]
    if a=='c' and b in num: return -pair(b,a)
    if (a,b)==('c','d'): return -1j*G[5]
    raise ValueError
class Cl:
    def __init__(s,L1,L2,dtype=complex): s.L1,s.L2=L1,L2; s.N=L1*L2; s.dtype=dtype
    def I(s,x,y): return (x%s.L1)+s.L1*(y%s.L2)
    def op(s,lst,coef=1.0): # product of Majoranas (site,sym) -> sparse spin operator
        l=list(lst); sg=1
        for i in range(len(l)):
            for j in range(len(l)-1-i):
                if l[j][0]>l[j+1][0]: l[j],l[j+1]=l[j+1],l[j]; sg=-sg
        M=sp.identity(1,dtype=complex,format='csr')
        for n in range(s.N):
            w=[a for (k,a) in l if k==n]; assert len(w)%2==0
            m=np.eye(4,dtype=complex)
            for k in range(0,len(w),2): m=m@pair(w[k],w[k+1])
            M=sp.kron(M,sp.csr_matrix(m),format='csr')
        return (coef*sg*M).astype(s.dtype)
    def loc(s,n,m,n2=None,m2=None):
        M=sp.identity(1,dtype=complex,format='csr')
        for k in range(s.N): M=sp.kron(M,sp.csr_matrix(m if k==n else (m2 if k==n2 else np.eye(4))),format='csr')
        return M.astype(s.dtype)
    def u(s,b): # list of link Majoranas with factor i
        k,x,y=b; n=s.I(x,y); return ((n,'R'),(s.I(x+1,y),'L')) if k=='x' else ((n,'U'),(s.I(x,y+1),'D'))
    def K(s,b): # bond term of H (without 1/2) in the Gamma form (1.3)
        k,x,y=b; n=s.I(x,y); A1=(G[1]-1j*G[1]@G[5])/r2; A2=(G[2]+1j*G[2]@G[5])/r2
        return s.loc(n,A1,s.I(x+1,y),A2) if k=='x' else s.loc(n,G[3],s.I(x,y+1),1j*G[4]@G[5])
    def Kmaj(s,b): # the same from  i u f' e , i u c' d
        k,x,y=b; n=s.I(x,y); U=list(s.u(b))
        if k=='y': return s.op(U+[(s.I(x,y+1),'c'),(n,'d')],1j*1j)
        n2=s.I(x+1,y); return sum(s.op(U+[(n2,p),(n,q)],1j*1j*c/2) for p in 'cd' for q,c in (('d',1),('c',-1)))
    def bonds(s): return [(k,x,y) for k in 'xy' for x in range(s.L1) for y in range(s.L2)]
    def plaq(s,x,y): return [('x',x%s.L1,y%s.L2),('y',(x+1)%s.L1,y%s.L2),('x',x%s.L1,(y+1)%s.L2),('y',x%s.L1,y%s.L2)]
    def ulist(s,bs): return sum((list(s.u(b)) for b in bs),[]),(1j)**len(bs)
    def W(s,x,y): l,c=s.ulist(s.plaq(x,y)); return s.op(l,c)
    def hol(s): 
        a=s.ulist([('x',x,0) for x in range(s.L1)]); b=s.ulist([('y',0,y) for y in range(s.L2)]); return s.op(*a),s.op(*b)
    def Afree(s,u,m=1.0): # one-particle A, basis c_n,d_n
        A=np.zeros((2*s.N,2*s.N))
        def add(a,b,v): A[a,b]+=v; A[b,a]-=v
        for n in range(s.N): add(2*n,2*n+1,m)
        for (k,x,y),v in u.items():
            n=s.I(x,y)
            if k=='y': add(2*s.I(x,y+1),2*n+1,v)
            else:
                n2=s.I(x+1,y)
                for p in (0,1):
                    add(2*n2+p,2*n+1,v/2); add(2*n2+p,2*n,-v/2)
        return A
def pfs(A):
    # robust: sign from real Schur of -> use product formula with orthogonal matrix
    import scipy.linalg as la
    T,Z=la.schur(A,output='real'); return np.sign(np.linalg.det(Z))*np.prod([np.sign(T[k,k+1]) for k in range(0,len(A),2)])
def matter_levels(A,parity_req): # energies of H=(1/2)sum_{a<b}A_ab i g_a g_b with prod(i c d)=parity_req
    N=len(A)//2; e=np.sort(np.linalg.eigvalsh(1j*A)); e=e[N:]; vac=(-1)**N*pfs(A); E0=-e.sum()/2
    out=[E0+sum(e[k] for k in c) for r in range(N+1) if vac*(-1)**r==parity_req for c in itertools.combinations(range(N),r)]
    return np.sort(out)
def parity_sign(C): # prod_r (i c d) = sign * prod_b u_b on physical states
    l=[];c=1
    for n in range(C.N): l+=[(n,'c'),(n,'d')]; c=c*1j
    a,ca=C.ulist(C.bonds()); M=C.op(l+a,c*ca); v=M[0,0] if M.nnz else 0; assert abs(M-v*sp.identity(M.shape[0])).max()<1e-12; return v.real
def u_for(C,F,hx,hy): # signs with fluxes F[x,y], holonomies hx (row 0), hy (column 0)
    import itertools as it
    u={b:1.0 for b in C.bonds()}; L1,L2=C.L1,C.L2
    fl=lambda x,y:np.prod([u[b] for b in C.plaq(x,y)])
    for y in range(L2-1):
        for x in range(L1):
            if fl(x,y)!=F[x,y]: u['x',x,y+1]*=-1
    for x in range(L1-1):
        if fl(x,L2-1)!=F[x,L2-1]: u['y',x+1,L2-1]*=-1
    if np.prod([u['x',x,0] for x in range(L1)])!=hx:
        for y in range(L2): u['x',0,y]*=-1
    if np.prod([u['y',0,y] for y in range(L2)])!=hy:
        for x in range(L1): u['y',x,0]*=-1
    assert all(fl(x,y)==F[x,y] for x in range(L1) for y in range(L2)); return u
def sector_basis(Ws,vals,dim,D,rng,dtype):
    B=(rng.normal(size=(D,dim))+1j*rng.normal(size=(D,dim))).astype(dtype)
    for W,v in zip(Ws,vals): B=(B+v*(W@B))/2
    Q,R=np.linalg.qr(B); assert abs(np.diag(R)).min()>1e-3*abs(np.diag(R)).max(); return Q
if __name__=="__main__":
    L1,L2,ns=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); dt=np.complex64 if L1*L2>=8 else complex
    C=Cl(L1,L2,dt); rng=np.random.default_rng(5); D=4**C.N; t=time.time()
    if C.N<=6: print("dictionary: bond terms, G form = Majorana form:",max(abs(C.K(b)-C.Kmaj(b)).max() for b in C.bonds()), " site term:",abs(C.loc(0,G[5])-C.op([(0,'c'),(0,'d')],1j)).max())
    H=sum(C.K(b) for b in C.bonds())+sum(C.loc(n,G[5]) for n in range(C.N)); H=(H/2).tocsr(); Ws=[C.W(x,y) for y in range(L2) for x in range(L1)]; hs=C.hol()
    print("cluster",L1,L2,"dim",D,"|[W,H]|",max(abs(W@H-H@W).max() for W in Ws[:2]),"hermitian",abs(H-H.getH()).max())
    ps=parity_sign(C); print("prod(i c d) = sign*prod u, sign",ps,"; (-1)^F with F=sum a^+a: (-1)^N*that")
    worst=0;w_wrong=0;w_bond=9;cnt=0; allF=[f for f in itertools.product((1,-1),repeat=C.N) if np.prod(f)==1]; secs=[(f,hx,hy) for f in allF for hx in(1,-1) for hy in (1,-1)]
    if ns<len(secs): secs=[secs[0],secs[-1]]+[secs[i] for i in rng.choice(len(secs),ns-2,replace=False)]
    Emin={}
    for f,hx,hy in secs:
        F=np.array(f).reshape(L2,L1).T; u=u_for(C,F,hx,hy); dim=2**(C.N-1)
        B=sector_basis(Ws[:-1]+list(hs),list(f[:-1])+[hx,hy],dim,D,rng,dt); h=B.conj().T@(H@B); e=np.linalg.eigvalsh(h.astype(complex))
        A=C.Afree(u); req=ps*np.prod(list(u.values())); fr=matter_levels(A,req); worst=max(worst,abs(e-fr).max()); w_wrong=max(w_wrong,abs(e-matter_levels(A,-req)).max()); u2=dict(u); u2['x',0,0]*=-1; w_bond=min(w_bond,abs(e-matter_levels(C.Afree(u2),req)).max()); cnt+=dim
        nv=f.count(-1); Emin[nv]=min(Emin.get(nv,9),e[0])
    print("sectors",len(secs),"levels compared",cnt,"of",D,"max error",worst,"| wrong parity rule: largest error",round(w_wrong,4),"| one bond wrong: smallest error",round(w_bond,4)); print("lowest energy by number of fluxes",{k:round(v,4) for k,v in sorted(Emin.items())},"time",round(time.time()-t,1))
    print("RESULT full_space:","EQUAL" if worst<1e-10 and w_wrong>.05 and w_bond>.05 else "DIFFERENT")
