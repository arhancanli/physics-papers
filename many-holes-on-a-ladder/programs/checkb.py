"""PROGRAM B (no import from tjw.py). Site basis, Jordan-Wigner on 2k sites, sparse matrices of the whole window; blocks by (holes, 2Sz, leg parity) after the
change to the rung basis; positivity by eigenvalues with the residual bound of Weyl.  usage: checkb.py cert.npz"""
import numpy as np, scipy.sparse as sp, sys, itertools, resource
z=dict(np.load(sys.argv[1],allow_pickle=False)); k=int(z['k']);b=int(z['b']);_,tr,Jl,Jr=[float(v) for v in z['par']];eh,kap,eps,d1,d3=[float(z[n]) for n in ('ehat','kappa','eps','d1','d3')];d2=float(z['d2']) if 'd2' in z else 0.;d4=float(z['d4']) if 'd4' in z else 0.
# one site: 0 empty, 1 up, 2 down. site number 2*rung+leg, rung by rung
au=sp.csr_matrix([[0,1,0],[0,0,0],[0,0,0.]]);ad=sp.csr_matrix([[0,0,1],[0,0,0],[0,0,0.]]);f=sp.diags([1.,-1,-1]);nn=sp.diags([0.,1,1]);sz=sp.diags([0.,.5,-.5]);spl=sp.csr_matrix([[0,0,0],[0,0,1],[0,0,0.]])
def chain(ops,n):
    M=sp.identity(1,format='csr')
    for i in range(n): M=sp.kron(M,ops.get(i,sp.identity(3)),format='csr')
    return M
def hop(i,j,n):
    M=None
    for a in (au,ad):
        o={i:a.T@f,j:a}; o.update({m:f for m in range(i+1,j)}); h=chain(o,n); M=h+h.T if M is None else M+h+h.T
    return -M
def exch(i,j,n): return chain({i:sz,j:sz},n)+.5*(chain({i:spl,j:spl.T},n)+chain({i:spl.T,j:spl},n))-.25*chain({i:nn,j:nn},n)
# rung basis written as combinations c+_1 c+_2 |0>: order of the certificate
r=2**-.5;U=np.zeros((9,9))
for col,ent in enumerate([[(0,0,1)],[(1,0,r),(0,1,r)],[(2,0,r),(0,2,r)],[(1,0,r),(0,1,-r)],[(2,0,r),(0,2,-r)],[(1,2,r),(2,1,-r)],[(1,1,1)],[(1,2,r),(2,1,r)],[(2,2,1)]]):
    for a,c,v in ent: U[3*a+c,col]=v
U=sp.csr_matrix(U)
def big(n):
    M=sp.identity(1,format='csr')
    for _ in range(n): M=sp.kron(M,U,format='csr')
    return M
Hn=np.array([2,1,1,1,1,0,0,0,0]);Sz=np.array([0,1,-1,1,-1,0,2,0,-2]);Pa=np.array([0,0,0,1,1,0,1,1,1])
def dig(n): return np.array(np.unravel_index(np.arange(9**n),(9,)*n)).T
def lowest(M):
    """rigorous lower bound for the smallest eigenvalue of a symmetric matrix: approximate eigenbasis Q: A = Q D Q^T + E"""
    if len(M)>2500:   # large blocks: Cholesky with a shift above the backward error
        M=(M+M.T)/2;n=len(M);s=4e-16*n*(np.abs(np.diag(M)).sum()+n)+1e-13*n
        try: np.linalg.cholesky(M-s*np.eye(n));return 0.
        except np.linalg.LinAlgError: return -1.
    M=(M+M.T)/2;n=len(M);w,Q=np.linalg.eigh(M);E=np.linalg.norm(M-(Q*w)@Q.T)+1e-13*n*(1+abs(w).max());o=np.linalg.norm(Q.T@Q-np.eye(n))+1e-13*n
    return (min(w[0],0)*(1+o)+max(w[0],0)*(1-o))-E
n=2*k;T=big(k);d=dig(k);hole=d<5;nh=Hn[d].sum(1);ok=True
pat=hole@(2**np.arange(k))
# local pieces in the site basis, changed to the rung basis at once
leg=[T.T@(hop(2*i,2*i+2,n)+hop(2*i+1,2*i+3,n))@T for i in range(k-1)];rung=[tr*(T.T@hop(2*i,2*i+1,n)@T) for i in range(k)]
xl=[Jl*(T.T@(exch(2*i,2*i+2,n)+exch(2*i+1,2*i+3,n))@T) for i in range(k-1)];xr=[Jr*(T.T@exch(2*i,2*i+1,n)@T) for i in range(k)]
G=sum(leg)/(k-1)+sum(rung)/k; diag=np.zeros(9**k); wl=np.zeros((9**k,k-1));wr=np.zeros((9**k,k))
for p in range(1,2**k):
    m=pat==p;h=[i for i in range(k) if p>>i&1];diag[m]-=eh*len(h)/k
    for i in h:
        for j in (i-1,i):
            if 0<=j<k-1: wl[m,j]=1/(k-1)
    for a,c in zip(h,h[1:]):
        N=c-a-1
        if N: diag[m]-=N*eh/(k-1-N);wr[np.ix_(m,range(a+1,c))]=1/(k-1-N);wl[np.ix_(m,range(a+1,c-1))]=1/(k-1-N)
    if h in ([0],[k-1]): diag[m]+=kap/2
    cen=sorted({k//2,(k-1)//2})
    for c in cen: diag[m&(nh==1)]-=d1*(h==[c])/len(cen)
diag-=np.where(nh>=3,d3*nh/k,0);diag-=np.where(nh!=2,d2*Hn[d[:,cen]].mean(1),0);wide=np.array([0]+[p.bit_length()-1-((p&-p).bit_length()-1) for p in range(1,2**k)])[pat]>=2;diag-=np.where((nh==2)&wide,d4*Hn[d[:,cen]].mean(1),0);diag-=eps*nh/k
G=G+sum(sp.diags(wl[:,i])@xl[i] for i in range(k-1))+sum(sp.diags(wr[:,i])@xr[i] for i in range(k))+sp.diags(diag);G=G.tocsr()
# X as an operator on 9^(k-1) states
dd=dig(k-1);R=[];C=[];V=[]
for nm in z:
    if nm.startswith('X_'):
        h,s,p=[int(v) for v in nm[2:].split('_')];key=z['key'+nm[1:]];B=z[nm];assert (B==B.T).all() and (Hn[dd[key]].sum(1)==h).all() and (Sz[dd[key]].sum(1)==s).all() and (Pa[dd[key]].sum(1)%2==p).all()
        a,c=np.nonzero(B);R.append(key[a]);C.append(key[c]);V.append(B[a,c])
X=sp.csr_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(9**(k-1),)*2);I9=sp.identity(9);G=G+sp.kron(X,I9,format='csr')-sp.kron(I9,X,format='csr')
# Y next to a hole on the first rung, mirror image next to a hole on the last rung
Y=z['Y'];und=dig(b);e4=np.array(list(itertools.product(range(5,9),repeat=b)));ky=e4@(9**np.arange(b)[::-1]);kym=e4[:,::-1]@(9**np.arange(b)[::-1]);a,c=np.nonzero(Y)
Yf=sp.csr_matrix((Y[a,c],(ky[a],ky[c])),shape=(9**b,)*2);Ym=sp.csr_matrix((Y[a,c],(kym[a],kym[c])),shape=(9**b,)*2);hP=sp.diags((np.arange(9)<5)*1.);uP=sp.diags((np.arange(9)>=5)*1.);rest=sp.identity(1)
for _ in range(k-1-b): rest=sp.kron(rest,uP)
G=(G+sp.kron(sp.kron(hP,Yf),rest)+sp.kron(sp.kron(rest,Ym),hP)).tocsr();assert abs(G-G.T).max()<1e-11
low={}
S=Sz[d].sum(1);P=Pa[d].sum(1)%2
lab=nh*1000+(S+50)*2+P;cov=0
for v in np.unique(lab[nh>0]):
    J=np.nonzero(lab==v)[0];row=G[J];cov+=row.nnz;M=row[:,J].toarray();assert abs(row).sum()-abs(M).sum()<1e-7
    if S[J[0]]<0: continue   # same as +S by the turn of all spins only if X is invariant: check the sign-reversed block too
    l=lowest(M);low[nh[J[0]]]=min(low.get(nh[J[0]],9),l)
for v in np.unique(lab[(nh>0)&(S<0)]):
    J=np.nonzero(lab==v)[0];l=lowest(G[J][:,J].toarray());low[nh[J[0]]]=min(low[nh[J[0]]],l)
print('windows: certified lowest eigenvalue by holes',' '.join('%d:%.2e'%(a,low[a]) for a in sorted(low)));ok&=min(low.values())>=0
# undoped pieces, spin 1/2 chains written with 4^N states
s2=[np.array([[0,.5],[.5,0]]),np.array([[0,.5],[-.5,0]]),np.array([[.5,0],[0,-.5]])]
def sb(i,j,N):
    M=0
    for a,A in enumerate(s2): M=M+(-1 if a==1 else 1)*sp.kron(sp.kron(sp.kron(sp.identity(2**i),A),sp.identity(2**(j-i-1))),sp.kron(A,sp.identity(2**(2*N-j-1))),format='csr')
    return M-.25*sp.identity(4**N)
Q=U[:,5:].toarray()[[4,5,7,8]];Qb=np.eye(1)
for _ in range(b): Qb=np.kron(Qb,Q)
Ys=Qb@Y@Qb.T;per=np.arange(4**b).reshape((4,)*b).transpose(range(b)[::-1]).ravel();Yr=Ys[np.ix_(per,per)]
bits=lambda N:np.array([bin(i).count('1') for i in range(4**N)])
def H0(N): return sum(Jr*sb(2*i,2*i+1,N) for i in range(N))+sum(Jl*(sb(2*i,2*i+2,N)+sb(2*i+1,2*i+3,N)) for i in range(N-1))
def minlow(H,N): 
    H=H.tocsr();c=bits(N);return min(lowest(H[np.nonzero(c==m)[0]][:,np.nonzero(c==m)[0]].toarray()) for m in range(2*N+1))
for N in range(k-1,7):
    H=H0(N)-sp.kron(Ys,sp.identity(4**(N-b)))-sp.kron(sp.identity(4**(N-b)),Yr);l=minlow(H,N)-N*eh-kap;print('open piece',N,'margin %.2e'%l);ok&=l>=0
import scipy.sparse.linalg as sl
H=H0(8);v=sl.eigsh(H,1,which='SA',tol=1e-9)[1][:,0];e8=v@(H@v)/(v@v)+1e-9;e6=minlow(H0(6),6);print('e <= %.9f <= ehat %.9f'%((e8-e6)/2,eh));ok&=(e8-e6)/2<=eh
print('eps %.7f kappa %.7f d1 %g d3 %g d2 %g d4 %g peak %.0f'%(eps,kap,d1,d3,d2,d4,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576));print('RESULT B','ALL PASSED' if ok else 'REFUSED')
