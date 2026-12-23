# Third set, written separately.  One five-orbital block: complete spectrum sector by sector (all 36 (Nup,Ndn)),
# kernel, gap, and J_0, Delta from the SECOND-ORDER ENERGY OF TWO BLOCKS (Lehmann sums), not from the integrals of rho^2.
import numpy as np, itertools, resource, sys
M=5
sig=np.zeros((M,M))
for i in range(M):
    for j in range(M):
        d=(i-j)%M
        if d in(1,4): sig[i,j]=1
        if d in(2,3): sig[i,j]=-1
assert all(sig[(2*i)%5,(2*j)%5]==-sig[i,j] for i in range(5) for j in range(5))
print("eigenvalues of sigma:",np.round(np.linalg.eigvalsh(sig),4))
confs={n:[sum(1<<i for i in c) for c in itertools.combinations(range(M),n)] for n in range(M+1)}
idx={n:{c:k for k,c in enumerate(confs[n])} for n in confs}
def cmat(i,n):   # c_i : n -> n-1 (one spin species, ordering sign = particles below i)
    A=np.zeros((len(confs[n-1]),len(confs[n]))) if n>0 else None
    for k,c in enumerate(confs[n]):
        if c>>i&1: A[idx[n-1][c^(1<<i)],k]=(-1)**bin(c&((1<<i)-1)).count("1")
    return A
C={(i,n):cmat(i,n) for n in range(1,M+1) for i in range(M)}
def T1(n):
    if n==0: return np.zeros((1,1))
    return sum(sig[i,j]*C[i,n].T@C[j,n] for i in range(M) for j in range(M))
def sector(nu,nd,t,U,s=1):
    a,b=len(confs[nu]),len(confs[nd])
    H=-t*s*(np.kron(T1(nu),np.eye(b))+np.kron(np.eye(a),T1(nd)))
    dg=[-U*sum(((cu>>i&1)-.5)*((cd>>i&1)-.5) for i in range(M)) for cu in confs[nu] for cd in confs[nd]]
    return H+np.diag(dg)
# contact operators: a_up: (nu,nd)->(nu-1,nd) : A_nu x 1 ; a_dn: (-1)^{nu} 1 x A_nd
A1={n:sum(C[i,n] for i in range(M)) for n in range(1,M+1)}
def aop(s,nu,nd):
    if s==0: return np.kron(A1[nu],np.eye(len(confs[nd])))
    return (-1)**nu*np.kron(np.eye(len(confs[nu])),A1[nd])
def run(U,t=1.0,verbose=True):
    ev={};vec={}
    for nu in range(6):
        for nd in range(6):
            w,v=np.linalg.eigh(sector(nu,nd,t,U)); ev[nu,nd]=w;vec[nu,nd]=v
    E0=min(w[0] for w in ev.values())
    lowN={N:min(ev[nu,N-nu][0] for nu in range(6) if 0<=N-nu<=5)-E0 for N in range(11)}
    allv=np.sort(np.concatenate(list(ev.values())))-E0
    ker=int((allv<1e-9*max(1,U)).sum())
    odd=min(lowN[N] for N in range(1,11,2))
    fm=vec[2,2][:,0]; fp=vec[3,3][:,0]          # N=4, N=6
    # letters on the block: list of (operator creating/annihilating) acting on f_p, f_m ; amplitude in eigenbasis
    # T_b = -sum_s (e^{iA/2} a*_s,x a_s,y + h.c.);  JW between blocks: a_x = a(x)1, a_y = Pi(x)a.  a*_x a_y = a*Pi (x) a ; a*_y a_x = (a*_x a_y)*= Pi a (x) a*
    f={+1:(3,3,fp),-1:(2,2,fm)}
    def ann(s,m):  # a_s f_m -> eigenbasis coefficients
        nu,nd,v=f[m]; w=aop(s,nu,nd)@v; tgt=(nu-(s==0),nd-(s==1)); return tgt,vec[tgt].T@w
    def cre(s,m):
        nu,nd,v=f[m]; tgt=(nu+(s==0),nd+(s==1)); w=aop(s,*tgt).T@v; return tgt,vec[tgt].T@w
    Apair=np.exp(1j*0.7)     # pair phase e^{iA_b}
    ph=np.exp(1j*0.35)       # electron phase
    states=[(+1,+1),(+1,-1),(-1,+1),(-1,-1)]
    def Ton(st):             # T_b |f_a f_b> = dict sector-> matrix (eigenbasis x eigenbasis)
        a,b=st; out={}
        for s in(0,1):
            # e^{iA/2} a*_x a_y : a*Pi (x) a ; Pi=+1 on f
            t1,c1=cre(s,a); t2,c2=ann(s,b); out[(t1,t2)]=out.get((t1,t2),0)-ph*np.outer(c1,c2)
            # h.c.: Pi a (x) a* : Pi on (a f_a), odd -> -1
            t1,c1=ann(s,a); t2,c2=cre(s,b); out[(t1,t2)]=out.get((t1,t2),0)+np.conj(ph)*np.outer(c1,c2)
        return out
    TT=[Ton(s) for s in states]
    h=np.zeros((4,4),complex)
    for i in range(4):
        for j in range(4):
            for key in TT[i]:
                if key in TT[j]:
                    e=ev[key[0]][:,None]+ev[key[1]][None,:]-2*E0
                    h[i,j]-=(np.conj(TT[i][key])*TT[j][key]/e).sum()
    # h = -(J0/2)(e^{iA}S+S- + h.c.) + J0 D S3S3 + c0 ; S+_xS-_y : |-,+> -> |+,->  : h[1,2]
    J0=-2*h[1,2]/Apair; diag=np.real(np.diag(h)); c3=(diag[0]+diag[3]-diag[1]-diag[2])
    lin=(abs(diag[0]-diag[3]),abs(diag[1]-diag[2])); D=c3/np.real(J0)
    rest=max(abs(h[0,1]),abs(h[0,2]),abs(h[0,3]),abs(h[1,3]),abs(h[2,3]))
    # overlap with S=5/2
    sm=0
    for i in range(M): sm=sm+aopi(1,i,3-1,3)@aopi(0,i,3,3)
    ov=abs(fm@(sm@fp))
    jD=max(D+np.sqrt(D*D*(2*m+1)**2+12-m*(m+1)) for m in(0,1,2)); nu_=np.sqrt(0.2527310098586630*jD)
    if verbose:
        print(f"U/t={U/t:6.1f} kernel dim over all 1024 states={ker}; lowest level by N=0..10 minus E0:",np.round([lowN[N] for N in range(11)],4))
        print(f"    gap={allv[ker]:.5f} (8t^2/U={8*t*t/U:.5f}, 10t^2/U={10*t*t/U:.5f}); lowest ODD state {odd:.4f} (U/2={U/2:.2f}); J0*U={np.real(J0)*U:.4f} (im {abs(np.imag(J0)):.1e}), Delta={D:.5f}, j={jD:.4f}, nu={nu_:.4f}; field terms {lin[0]:.1e} {lin[1]:.1e}, other entries {rest:.1e}; |<f-|sum b|f+>|={ov:.4f}")
    return J0*U,D
def aopi(s,i,nu,nd):
    if s==0: return np.kron(C[i,nu],np.eye(len(confs[nd])))
    return (-1)**nu*np.kron(np.eye(len(confs[nu])),C[i,nd])
for U in (10,20,40,100,400,2000): r=run(float(U))
print("richardson: (J0U-36)*(U/t)^2 and (Delta-1/9)*(U/t)^2:",[(U,round(float(np.real(run(float(U),verbose=False)[0]-36))*U*U,2),round((run(float(U),verbose=False)[1]-1/9)*U*U,3)) for U in(100,400,1000)])
# largest U/t range where Dl<=0.46 : bisection
lo,hi=10.,20.
for _ in range(40):
    mid=(lo+hi)/2
    if run(mid,verbose=False)[1]>0.46: lo=mid
    else: hi=mid
print("Delta=0.46 at U/t =",round(hi,3))
# exact effective block operator -(2t^2/U)[S(S+1)-2 S3^2] check on the 32 pair states by second order sum
U,t=1.0,1e-3
P=[]
for N in range(0,11,2):
    n=N//2; w,_=np.linalg.eigh(sector(n,n,t,U)); P+=list(w[:len(confs[n])]+1.25*U)
P=np.sort(np.array(P))*U/t/t
ex=[]
mult={5:1,3:4,1:5}
for TS,m in mult.items():
    for a in range(-TS,TS+1,2): ex+=[-2*((TS/2)*(TS/2+1)-2*(a/2)**2)]*m
ex=np.sort(ex); sh=np.mean(P-ex)
print("32 pair levels, t/U=1e-3: max |numerics-(formula+const)| in units t^2/U:",np.abs(P-ex-sh).max(),"const",round(sh,4),"levels",np.round(np.unique(np.round(ex-ex[0],6)),3))
print("RESULT done MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
