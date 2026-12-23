# First internal check, own program: T > 0, Theorem 2.6, constants, scaling. Expected memory < 200 MB, one thread.
import numpy as np, scipy.special as ss, scipy.integrate as si, scipy.optimize as so, resource, time, sys
np.random.seed(7); J=1.; T0=time.time()
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>590: print("ABORT memory",m); sys.exit(1)
    return m
ring4=(4,[(0,1),(1,2),(2,3),(3,0)]); two=(2,[(0,1),(1,0)]); t2x2=(4,[(0,1),(1,0),(2,3),(3,2),(0,2),(2,0),(1,3),(3,1)])
def lap(g,A):
    V,b=g; D=np.zeros((V,V),complex)
    for (x,y),a in zip(b,A): D[x,x]+=1;D[y,y]+=1;D[x,y]-=np.exp(1j*a);D[y,x]-=np.exp(-1j*a)
    return D
print("== constants by heat kernel quadrature")
def I(d): 
    f=lambda v:2*np.pi**-.5*ss.ive(0,2*v*v)**d                       # t=v^2
    return si.quad(f,0,30,limit=400)[0]+si.quad(f,30,np.inf,limit=400)[0]
I2,I3=I(2),I(3); W=si.quad(lambda t:ss.ive(0,2*t)**3,0,50,limit=400)[0]+si.quad(lambda t:ss.ive(0,2*t)**3,50,np.inf,limit=400)[0]
print(f"I_2={I2:.6f} I_3={I3:.6f} W_3={W:.6f} 2W_3={2*W:.6f}; U/J bounds 2/I_d^2 = {2/I2**2:.5f}, {2/I3**2:.5f}; r bounds {1/I2**2:.5f}, {1/I3**2:.5f}")
class Full:
    """all charge sectors, |n-shift| cut; dense blocks"""
    def __init__(s,V,lo,hi):
        s.V=V; n=np.array(np.meshgrid(*[np.arange(lo,hi+1)]*V,indexing='ij')).reshape(V,-1).T; S=n.sum(1); s.b=[]
        for N in range(S.min(),S.max()+1):
            m=n[S==N]; ix={tuple(r):i for i,r in enumerate(m)}; h={}
            for x in range(V):
                for y in range(V):
                    if x!=y:
                        p=[]
                        for i,r in enumerate(m):
                            q=r.copy();q[x]-=1;q[y]+=1; j=ix.get(tuple(q))
                            if j is not None:p.append((j,i))
                        h[x,y]=np.array(p,dtype=int).reshape(-1,2)
            s.b.append((N,m,h))
    def blocks(s,U,M,q=0.):
        for N,m,h in s.b:
            H=np.diag((U/2)*((m-q)**2).sum(1)+np.trace(M).real).astype(complex)
            for (x,y),p in h.items():
                if len(p) and abs(M[x,y])>0: H[p[:,0],p[:,1]]+=M[x,y]
            yield m,h,H
    def E(s,U,M,q=0.): return min(np.linalg.eigvalsh(H)[0] for _,_,H in s.blocks(U,M,q))
    def F(s,U,M,T,q=0.):
        e=np.concatenate([np.linalg.eigvalsh(H) for _,_,H in s.blocks(U,M,q)]); return -T*ss.logsumexp(-e/T)
    def FG(s,U,M,T):                                                  # F and matrix C_xy=<conj u_x u_y>
        L=[(m,h)+np.linalg.eigh(H) for m,h,H in s.blocks(U,M)]; e0=min(e[0] for _,_,e,_ in L); Z=0;C=np.zeros((s.V,s.V),complex)
        for m,h,e,v in L:
            w=np.exp(-(e-e0)/T); Z+=w.sum(); r=(v*w)@v.conj().T
            for (x,y),p in h.items():
                if len(p): C[x,y]+=r[p[:,1],p[:,0]].sum()
        C/=Z; C[np.arange(s.V),np.arange(s.V)]=1; return e0-T*np.log(Z),C
S=Full(4,-2,2); S1=Full(4,-1,2)
print("== (**): needed/allowed cost, adversarial over A,t,s; control: drop the entropy term T n_j")
wg=wc=0
for name,g in (("ring4",ring4),("2x2 double",t2x2)):
    nb=len(g[1])
    for U,T in ((2.,.3),(2.,1.),(4.,.3),(4.,2.),(8.,.2),(8.,1.)):
        F0=S.F(U,J/2*lap(g,np.zeros(nb)),T)
        def ratio(p,ent=1.):
            A=p[:nb];D=lap(g,A);l,v=np.linalg.eigh(D);l=np.maximum(l,0);t=np.abs(p[nb:nb+4]);s=np.exp(p[nb+4:])
            F,C=S.FG(U,J/2*D,T); n=np.einsum('xj,xy,yj->j',v,C,v.conj()).real             # <|c_j|^2>=sum v_j(x) conj v_j(y) <conj u_x u_y>
            cost=(J*l*s/2+t*t*(U/4+ent*T*n)/s).sum(); return 0. if cost<1e-9 else -((J*l*t*(1-t/2)*n).sum()-(F-F0))/cost
        for ent in (1.,0.):
            best=0
            for k in range(2 if nb>4 else 3):
                p0=np.concatenate([np.random.uniform(-np.pi,np.pi,nb)*(k%2)*.6,np.random.uniform(.05,1,4),np.log(np.random.uniform(.2,2,4))])
                best=min(best,so.minimize(ratio,p0,args=(ent,),method='Nelder-Mead',options=dict(maxfev=130,adaptive=True)).fun)
            if ent: wg=max(wg,-best)
            else: wc=max(wc,-best)
    print(f"{name}: worst so far with entropy term {wg:.4f}, without {wc:.4f}   {time.time()-T0:.0f}s mem {mem():.0f}",flush=True)
print(f"RESULT (**) worst {wg:.4f} (must be <=1); without T n_j {wc:.4f} (no condition here; the control is in check1_two_sites)")
print("== entropy step: S(rho)-int p_z S(rho_z) by Monte Carlo against sum ln(1+t^2 n/s); angle grid, all c_j diagonal")
def grid(g,N,U,A,T):
    V,b=g; th=2*np.pi*np.arange(N)/N; ch=np.arange(N)-(N-1)//2; k1=(np.exp(1j*np.subtract.outer(th,th)[...,None]*ch)*(U/2*ch**2)).sum(-1).real/N
    ang=np.array(np.meshgrid(*[th]*V,indexing='ij')).reshape(V,-1); K=np.zeros((N**V,N**V))
    for x in range(V): K+=np.kron(np.kron(np.eye(N**x),k1),np.eye(N**(V-1-x)))
    K[np.diag_indices(N**V)]-=sum(J*np.cos(ang[x]-ang[y]-a) for (x,y),a in zip(b,A)); e,v=np.linalg.eigh(K); w=np.exp(-(e-e[0])/T);w/=w.sum()
    return (v*w)@v.T,w,np.exp(1j*ang)
ent=lambda w:-(w[w>1e-300]*np.log(w[w>1e-300])).sum()
for g,N,U,T,K,sc in ((two,13,1.,.5,500,1.),(two,13,1.,.5,500,.1),(two,15,.5,1.5,500,.3),(two,11,4.,.3,500,.3),(ring4,5,2.,.6,60,.4)):
    V=g[0];A=np.random.uniform(-1,1,len(g[1]));rho,w,u=grid(g,N,U,A,T);l,v=np.linalg.eigh(lap(g,A)); c=v.conj().T@u; pd=np.diag(rho).copy();pd/=pd.sum()
    n=(abs(c)**2)@pd; t=np.random.uniform(.3,1,V); s=sc*np.random.uniform(.5,1.5,V); acc=[]
    for k in range(K):
        i=np.random.choice(len(pd),p=pd); z=t*c[:,i]+np.sqrt(s/2)*(np.random.randn(V)+1j*np.random.randn(V))
        lg=-(abs(z[:,None]-t[:,None]*c)**2/s[:,None]).sum(0)/2; ch=np.exp(lg-lg.max()); r=ch[:,None]*rho*ch[None]; e=np.linalg.eigvalsh(r); e=np.maximum(e,0);acc.append(ent(e/e.sum()))
    I_=ent(w)-np.mean(acc); print(f"V={V} grid {N} U={U} T={T} s~{sc}: S(rho)={ent(w):.4f} information {I_:.4f} +- {np.std(acc)/K**.5:.4f} <= bound {np.log(1+t*t*n/s).sum():.4f}  {time.time()-T0:.0f}s",flush=True)
print("== Theorem 2.6, random gauge fields: parallelogram and monotonicity (min slack must be >= 0); control offset 1/2")
for q,Sx in ((0.,S),(.5,S1)):
    pm=9;mu=9;mj=9;dbl=9
    for name,g in (("ring4",ring4),("2x2",t2x2)):
        nb=len(g[1])
        for k in range(14):
            U=np.random.choice([1.5,4.,10.]);T=np.random.choice([.15,1.]);a=np.random.uniform(0,np.pi);b=np.random.uniform(0,np.pi)
            if k%2: A=np.random.uniform(-np.pi,np.pi,nb);B=np.random.uniform(-np.pi,np.pi,nb)
            else: A=np.zeros(nb);B=A.copy();A[0]=a;B[0]=b
            f=[(lambda X,UU=U,JJ=1.,TT=TT:(Sx.E(UU,JJ*J/2*lap(g,X),q) if TT==0 else Sx.F(UU,JJ*J/2*lap(g,X),TT,q))) for TT in (0,T)]
            for h in f:
                z=h(0*A);DA=h(A)-z;DB=h(B)-z; pm=min(pm,2*DA+2*DB-(h(A+B)-z)-(h(A-B)-z)); dbl=min(dbl,4*DA-(h(2*A)-z))
                mu=min(mu,DA-(h(A,1.1*U)-h(0*A,1.1*U))); mj=min(mj,(h(A,U,1.1)-h(0*A,U,1.1))-DA)
    print(f"offset {q}: min slack parallelogram {pm:+.3e}, doubling {dbl:+.3e}, U-monotone {mu:+.3e}, J-monotone {mj:+.3e}  {time.time()-T0:.0f}s",flush=True)
print("== scaling of (M) over phi in [pi/2,pi], in units (J/2)phi^2 L^(d-2)")
def lam(d,L,ph):
    e1=2-2*np.cos((2*np.pi*np.arange(L)+ph)/L); e0=2-2*np.cos(2*np.pi*np.arange(L)/L); x=e1
    for _ in range(d-1): x=np.add.outer(x,e0).ravel()
    return np.sort(x)
for d,r,Ls in ((2,2.40,(16,64,256,512)),(2,1.,(4,16,64,256)),(3,4.80,(8,32,96)),(3,1.,(4,16,64))):
    out=[]
    for L in Ls:
        m=9
        for ph in np.linspace(np.pi/2,np.pi,5):
            l=lam(d,L,ph); x=l[0]/l; m=min(m,(l[0]*L**d/2-np.sqrt(r)*(np.sqrt(l)*(x/(1+np.sqrt(1-x)))).sum())/(ph**2*L**(d-2)/2))
        out.append(f"L={L}: {m:.4f}")
    print(f"d={d} r={r}: "+", ".join(out)+f"   limit {1-(I2 if d==2 else I3)*np.sqrt(r):.4f}")
print("== T>0, d=3: the bound of Section 5 with its own s_j,t_j, worst case over all n_j>=0 with sum n_j=V, unit (J/2)phi^2 L")
for r,tau in ((.5,.2),(1.,.5)):
    nb=None
    for L in (8,16,32,64):
        bst=-9e9
        for ze in (.02,.05,.1,.2):
            for de in (.05,.1,.3,.7):
                m=9e9
                for ph in (np.pi/2,np.pi):
                    l=lam(3,L,ph).astype(np.float64); V=L**3; ns=tau/l+np.sqrt((tau/l)**2+r/l); ss_=np.sqrt(tau**2+r*l); X=(.5-ze)*l[0]; K_=(1+de)**2/de; lo=l<=K_*l[0]
                    t=np.where(lo,1.,(1+de)*X*ns/ss_); s=np.where(lo,np.maximum(tau/(ze*l),np.sqrt(r/l)),t*ns)
                    a=l*t*(1-t/2)-tau*t*t/s; b=l*s/2+t*t*(r/2)/s; m=min(m,(V*a.min()-b.sum())/(ph**2*L/2))
                    assert a.min()>=X*(1-1e-9) 
                bst=max(bst,m)
        print(f"r={r} T/J={tau} L={L}: {bst:+.4f}",end="; ")
    print(f"lower estimate of the limit {1-I3*r**.5-2*W*tau:.4f}")
print("== Theorem 2.3: tau_1(A) for gauge fields with flux, d=2; V^2 l_1 large must force tau_1 <= I_2 + small")
for L in (6,12,20):
    row=[]
    for kind in range(5):
        V=L*L; id=lambda x,y:(x%L)+L*(y%L); b=[];A=[]
        for x in range(L):
            for y in range(L):
                b.append((id(x,y),id(x+1,y)));A.append((0,3/L**2*(1 if x+y==0 else 0),0,1.5,3.)[kind]*(np.random.uniform(-1,1) if kind>2 else 1)+(2*np.pi*y/L**2 if kind==2 else 0))
                b.append((id(x,y),id(x,y+1)));A.append((0,0,0,1.5,3.)[kind]*np.random.uniform(-1,1)-(2*np.pi*x/L if kind==2 and y==L-1 else 0))
        A=np.array(A); 
        if kind==0: A[0]=1e-3
        l=np.linalg.eigvalsh(lap((V,b),A)); row.append(f"V^2l_1={V*V*l[0]:.3g}: {(l**-.5).sum()/V:.3f}")
    print(f"L={L}: "+"; ".join(row))
print(f"END {time.time()-T0:.0f}s max memory {mem():.0f} MB")
