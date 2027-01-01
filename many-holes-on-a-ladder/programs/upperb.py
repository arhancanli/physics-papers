"""PROGRAM B for the upper bound (imports nothing of ours): energy as a sum of two-rung expectation values, operators from a Jordan-Wigner chain of 4 sites;
e_low from the ring of 10 rungs in the spin-1/2 basis.  usage: upperb.py state.npz ..."""
import numpy as np, sys, resource, scipy.sparse as sp, scipy.sparse.linalg as sl
au=np.array([[0,1,0],[0,0,0],[0,0,0.]]);ad=np.array([[0,0,1],[0,0,0],[0,0,0.]]);f=np.diag([1.,-1,-1]);n1=np.diag([0.,1,1]);s1=np.diag([0.,.5,-.5]);sp1=np.array([[0,0,0],[0,0,1],[0,0,0.]]);I3=np.eye(3)
def ch(ops,n):
    M=np.eye(1)
    for i in range(n): M=np.kron(M,ops.get(i,I3))
    return M
def hop(i,j,n):
    M=0
    for a in (au,ad): o={i:a.T@f,j:a};o.update({m:f for m in range(i+1,j)});h=ch(o,n);M=M+h+h.T
    return -M
def ex(i,j,n): return ch({i:s1,j:s1},n)+.5*(ch({i:sp1,j:sp1.T},n)+ch({i:sp1.T,j:sp1},n))-.25*ch({i:n1,j:n1},n)
r=2**-.5;U=np.zeros((9,9))
for c,e in enumerate([[(0,1)],[(3,r),(1,r)],[(6,r),(2,r)],[(3,r),(1,-r)],[(6,r),(2,-r)],[(5,r),(7,-r)],[(4,1)],[(5,r),(7,r)],[(8,1)]]):
    for a,v in e: U[a,c]=v
def ring10(Jl,Jr):
    """largest mu with a positive W: G(W) - mu W > 0; blocks of 5 rungs = 10 spins, first rung spins 0,1, last rung spins 8,9"""
    X=sp.csr_matrix([[0,.5],[.5,0]]);K=sp.csr_matrix([[0,.5],[-.5,0]]);Z=sp.diags([.5,-.5]);op=lambda A,i:sp.kron(sp.kron(sp.identity(2**i),A),sp.identity(2**(9-i)),format='csr')
    S=[[op(A,i) for A in (X,K,Z)] for i in range(10)];dot=lambda i,j:S[i][0]@S[j][0]-S[i][1]@S[j][1]+S[i][2]@S[j][2]-.25*sp.identity(1024)
    A=sum(Jr*dot(2*i,2*i+1) for i in range(5))+sum(Jl*(dot(2*i,2*i+2)+dot(2*i+1,2*i+3)) for i in range(4))
    def G(M):
        o=A@M+(A@M.T).T-Jl*M
        for i in (0,1,8,9):
            for c in S[i]: o-=Jl*(c@(c@M.T).T)
        return o
    M=np.eye(1024)/32;sh=6.*Jr;tau=.9/(8*Jr+8*Jl)
    for it in range(1200):   # plain power steps, then the Rayleigh quotient
        N=M-tau*(G(M)+0*M);N/=np.linalg.norm(N);d=np.linalg.norm(N-M);M=N
        if d<3e-9: break
    M=(M+M.T)/2;E=(M*G(M)).sum()/(M*M).sum();W=M/abs(M).max()
    # a little of the identity makes W and G(W)-mu W safely positive
    for dl in (1e-6,1e-5,1e-4,1e-3):
        V=W+dl*np.eye(1024);Q=G(V);Q=(Q+Q.T)/2;L=np.linalg.cholesky((V+V.T)/2-1e-10*np.eye(1024));Y=np.linalg.solve(L,np.linalg.solve(L,Q).T);mu=np.linalg.eigvalsh((Y+Y.T)/2)[0]-1e-7
        R=Q-mu*V;R=(R+R.T)/2
        try: np.linalg.cholesky(R-1e-10*np.eye(1024));best=max(mu,locals().get('best',-99))
        except np.linalg.LinAlgError: pass
    return best/10,E/10,it
memo={}
for fn in sys.argv[1:]:
    d=np.load(fn,allow_pickle=False);t,tr,Jl,Jr=[float(v) for v in d['par']];B=[np.einsum('xs,asb->axb',U,d['a%03d'%i].astype(float)) for i in range(sum(n[0]=='a' for n in d.files))];l=len(B)
    hl=t*(hop(0,2,4)+hop(1,3,4))+Jl*(ex(0,2,4)+ex(1,3,4));hr=tr*hop(0,1,2)+Jr*ex(0,1,2)
    R=[None]*(l+1);R[l]=np.ones((1,1))
    for i in range(l-1,-1,-1): R[i]=np.einsum('asb,bc,dsc->ad',B[i],R[i+1],B[i],optimize=True)
    L=np.ones((1,1));E=0;dens=[]
    for i in range(l):
        x=np.einsum('ab,bsc->asc',L,B[i],optimize=True);rho=np.einsum('asc,atd,cd->st',x,B[i],R[i+1],optimize=True);E+=(rho*hr).sum()
        if i in (0,l-1): dens.append([(rho*np.kron(n1,I3)).sum(),(rho*np.kron(I3,n1)).sum()])
        if i<l-1:
            y=np.einsum('asc,ctd->astd',x,B[i+1],optimize=True);y=np.einsum('astd,de->aste',y,R[i+2],optimize=True);z=np.einsum('asc,ctd->astd',B[i],B[i+1],optimize=True)
            E+=(np.einsum('aste,auve->stuv',y,z,optimize=True).reshape(81,81)*hl).sum()
        L=np.einsum('asc,asd->cd',x,B[i],optimize=True)
    nr=R[0][0,0];E/=nr;dens=np.array(dens)/nr;m=int(fn.rsplit('_',1)[1].split('.')[0]);holes=2*l-sum(0 for _ in [0]);
    if (Jl,Jr) not in memo: memo[Jl,Jr]=ring10(Jl,Jr);print('e_low %.8f (ring of 10: %.8f, %d steps)'%memo[Jl,Jr])
    cut=Jl/4*(dens[0]*dens[1]).sum();print(fn.split('/')[-1],'par',[t,tr,Jl,Jr],'E %.7f cut gain %.5f c <= %.6f peak %.0f'%(E,cut,(E+1e-5+1e-6-cut-l*memo[Jl,Jr][0])/(2*m),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576),flush=True)
