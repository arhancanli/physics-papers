# Test set one, floating point. (a) Moments of the repeated weak measurement of Section 4 on 3 sites with a random complex strength matrix, against
# their limit for many rounds. (b) Theorem 2.1 on rings of 4, 6, 8 sites and tori 4x2, 4x4 with random gauge fields (exact lowest states).
# (c) The bound at first order in the strength without field. The program stops itself above 450 MB.
import numpy as np, itertools, resource, sys, time
from functools import reduce
import scipy.sparse as sp, scipy.sparse.linalg as sla
from scipy.linalg import expm, solve_continuous_lyapunov
rng=np.random.default_rng(5)
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>450: print("STOP memory",m); sys.exit(1)
sm=np.array([[0,0],[1,0]],float); s3=np.diag([.5,-.5]); I2=np.eye(2)      # S^-: up->down
H_=lambda M:(M+M.conj().T)/2
def fun(D,f): l,v=np.linalg.eigh(H_(D)); return (v*f(l))@v.conj().T
# ---------- moments of the many-round measurement, 3 sites, general complex D ----------
V=3; op=lambda o,x:reduce(np.kron,[o if y==x else I2 for y in range(V)]); Sm=[op(sm,x) for x in range(V)]; S3=[op(s3,x) for x in range(V)]
X=rng.normal(size=(V,V))+1j*rng.normal(size=(V,V)); D=.25*X@X.conj().T+.2*np.eye(V); c=fun(D,np.sqrt); ci=np.linalg.inv(c)
psi=rng.normal(size=8)+1j*rng.normal(size=8); psi/=np.linalg.norm(psi); rho=np.outer(psi,psi.conj())
def rounds(n):
    ops=[]; Ls=[sum(c[j,x]*Sm[x] for x in range(V)) for j in range(V)]
    for j,L in enumerate(Ls): ops+=[(j,1,L+L.conj().T),(j,1j,-1j*(L-L.conj().T))]
    eig=[(j,u)+np.linalg.eigh(O) for j,u,O in ops]; eps=1/n
    # Schroedinger picture: r0 = unconditional state, r1[x] = E[w_x ; rho], r1c = E[conj w_x ; rho], r2[x][y]=E[w_x conj w_y ; rho]
    r0=rho.copy(); r1=np.zeros((V,8,8),complex); r1c=r1.copy(); r2=np.zeros((V,V,8,8),complex)
    for _ in range(n):
        for j,u,l,v in eig:
            d=l[:,None]-l[None,:]; m=(l[:,None]+l[None,:])/2; g=np.exp(-eps*d*d/8); co=ci[:,j]*u/(2*np.sqrt(eps))/n    # w_x += co_x*zeta, zeta mean sqrt(eps) m, var 1
            to=lambda r:v.conj().T@r@v; fr=lambda r:v@r@v.conj().T
            R0,R1,R1c,R2=to(r0),to(r1),to(r1c),to(r2); e=np.sqrt(eps)*m
            r2=fr(g*(R2+np.einsum('x,yab,ab->xyab',co,R1c,e)+np.einsum('y,xab,ab->xyab',co.conj(),R1,e)+np.einsum('x,y,ab,ab->xyab',co,co.conj(),R0,1+e*e)))
            r1=fr(g*(R1+np.einsum('x,ab,ab->xab',co,R0,e))); r1c=fr(g*(R1c+np.einsum('x,ab,ab->xab',co.conj(),R0,e))); r0=fr(g*R0)
    C1=np.array([[np.trace(r1c[y]@Sm[x]) for y in range(V)] for x in range(V)])     # E[S^-_x conj w_y]
    C2=np.array([[np.trace(r2[x,y]) for y in range(V)] for x in range(V)]); hb=np.trace(r0@(Sm[0].T@Sm[1])); return C1,C2,hb
def ode(n=2000):
    ex=lambda O:np.trace(rho@O); La=np.diag(D).real
    Cc=np.array([[ex((Sm[x]@Sm[y].T+Sm[y].T@Sm[x])/2) for y in range(V)] for x in range(V)]); R=np.array([[4*ex(S3[x]@S3[y]) for y in range(V)] for x in range(V)])
    f=lambda C,R:(-(La[:,None]+La[None,:])/2*C+D*R/2, -(La[:,None]+La[None,:])*R+4*np.real(D*C.T))
    h=1/n; C1=0; C2=0; t=0
    def w(t,C): E=np.exp(-(1-t)*La/2); F=(1-E)*2/La; return E[:,None]*C, F[:,None]*C+C*F[None,:]
    for i in range(n):
        k1=f(Cc,R); k2=f(Cc+h/2*k1[0],R+h/2*k1[1]); Cm=Cc+h/2*k2[0]; k3=f(Cm,R+h/2*k2[1]); k4=f(Cc+h*k3[0],R+h*k3[1])
        Cn=Cc+h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); Rn=R+h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); a,b,c_=w(t,Cc),w(t+h/2,(Cc+Cn)/2-h/8*(f(Cn,Rn)[0]-f(Cc,R)[0])),w(t+h,Cn)
        C1=C1+h/6*(a[0]+4*b[0]+c_[0]); C2=C2+h/6*(a[1]+4*b[1]+c_[1]); Cc,R=Cn,Rn; t+=h
    return C1,C2+np.linalg.inv(D)/2,Cc[1,0],np.diag(Cc)
o=ode()
for n in (50,200,800):
    r=rounds(n); print("moments: rounds",n,"errors E[S wbar] %.1e  E[w wbar] %.1e  <S+S-> %.1e"%tuple(np.abs(a-b).max() for a,b in zip(r,o)))
print("RESULT diagonal of the correlation matrix after all rounds minus 1/2:",np.abs(o[3]-.5).max()); guard()
# ---------- arrays ----------
def lattice(dims):
    d=len(dims); V=int(np.prod(dims)); co=list(np.ndindex(*dims)); ix={c:i for i,c in enumerate(co)}; b=[]
    for c in co:
        for m in range(d): e=list(c); e[m]=(e[m]+1)%dims[m]; b.append((ix[c],ix[tuple(e)]))
    return d,V,b,np.array([(-1)**sum(c) for c in co])
class Spin:
    def __init__(s,V,bonds,N):
        st=np.array([sum(1<<i for i in cc) for cc in itertools.combinations(range(V),N)],dtype=np.int64); st.sort(); s.n=len(st); s.V,s.b=V,bonds; s.pair={}
        for x in range(V):
            for y in range(V):
                if x!=y:
                    k=np.nonzero(((st>>y)&1==1)&((st>>x)&1==0))[0]; s.pair[x,y]=(k,np.searchsorted(st,st[k]^(1<<x)^(1<<y)))   # S+_x S-_y
    def H(s,A):
        M=sp.csr_matrix((s.n,s.n),dtype=complex)
        for (x,y),a in zip(s.b,A): k,t=s.pair[x,y]; M=M-sp.csr_matrix((np.full(len(k),np.exp(1j*a)),(t,k)),shape=(s.n,s.n))
        return M+M.conj().T
    def low(s,A):
        H=s.H(A)
        if s.n<300: w,v=np.linalg.eigh(H.toarray()); return w[0],v[:,0]
        w,v=sla.eigsh(H,k=1,which='SA',tol=1e-10); return w[0],v[:,0]
    def corr(s,v):
        G=np.eye(s.V,dtype=complex)/2
        for (x,y),(k,t) in s.pair.items(): G[x,y]=np.vdot(v[t],v[k])
        return G                                                                    # <S+_x S-_y>, diagonal 1/2
def Lap(V,b,A):
    D=np.zeros((V,V),complex)
    for (x,y),a in zip(b,A): D[x,x]+=1;D[y,y]+=1;D[x,y]-=np.exp(1j*a);D[y,x]-=np.exp(-1j*a)
    return D
for dims,nt in (((4,),60),((6,),40),((8,),20),((4,2),40),((4,4),4)):
    d,V,b,eps=lattice(dims); secs=[Spin(V,b,N) for N in (V//2,V//2-1)]; guard(); E0,v0=secs[0].low(np.zeros(len(b))); jd=np.sqrt(d*(d+1)); mx=-9; mxf=-9; viol=0; gd=9
    for it in range(nt):
        A=rng.uniform(-np.pi,np.pi,len(b))*rng.choice([1,.4,.1]); cand=[(s,)+s.low(A) for s in secs]+[(secs[1],)+secs[1].low(-A)]; EA=min(c_[1] for c_ in cand); S,EA,v=min(cand[:2],key=lambda q:q[1]); 
        G=S.corr(v); C=G.T; Dl=Lap(V,b,A); l1=np.linalg.eigvalsh(Dl)[0]
        if l1<1e-6: continue
        W0=np.diag(rng.random(V)**rng.choice([0,1,4])).astype(complex); q=fun(Dl,lambda x:x**-.5); W0/=np.linalg.eigvalsh(H_(q@W0@q))[-1]
        gd=min(gd,np.linalg.eigvalsh(H_(fun(Dl,lambda x:x*(4*d-x)/(2*d))-W0))[0]); bond=np.array([2*(np.exp(1j*a)*G[x,y]).real for (x,y),a in zip(b,A)])   # <B_b>
        for smax in (.02,.3,.8):
            for mu in (.5,np.sqrt(jd),3.):
                ns=60; h=smax/ns; e2=np.ones(V); gain=0; TrZ=0                       # e2 = e^{2 lambda}
                for i in range(ns):
                    sg=(i+.5)*h; Ds=Dl-sg*W0; inv=np.linalg.inv(Ds); om=fun((inv+eps[:,None]*inv*eps)/2,lambda x:x**-.5); Z=solve_continuous_lyapunov(om,W0)
                    z=np.diag(Z).real/mu; gain+=h/2*(np.diag(W0).real/(e2+h/2*z)).sum(); e2=e2+h*z; TrZ+=h*np.trace(Z).real
                o=e2**-.5; need=gain-(-sum(o[x]*o[y]*B for (x,y),B in zip(b,bond))-E0); qf=need/(mu/2*TrZ); viol+=qf>1+1e-6; mx=max(mx,qf)
                full=(gain-(EA-E0))/((mu/2+jd/2/mu)*TrZ); viol+=full>1+1e-6; mxf=max(mxf,full)
    # sharp test at A=0, first order in the strength: Tr C W <= (mu/2) Tr Z + (1/2mu) sum_x Z_xx <star_x>, W Hermitian block, regularised zero modes excluded
    G=secs[0].corr(v0); Dl=Lap(V,b,np.zeros(len(b))); l,U=np.linalg.eigh(Dl+1e-9*np.diag(eps)); ir=-9
    for it in range(200):
        t=rng.random()*rng.choice([.3,1]); K=np.zeros((V,V),complex)
        Dt=Dl+t*0; keep=[i for i in range(V) if 1e-6<l[i]<4*d-1e-6]; f=lambda x:np.where((x>1e-6)&(x<4*d-1e-6),np.sqrt(np.clip(x*(4*d-x),0,None)/(2*d)),0)
        X=rng.normal(size=(V,V))+1j*rng.normal(size=(V,V)); X=X@X.conj().T if it%2 else np.outer(X[0],X[0].conj()); P=fun(Dl,lambda x:((x>1e-6)&(x<4*d-1e-6))*1.); X=P@X@P; X=(X+eps[:,None]*X*eps)/2
        om=fun(Dl,f); Z=H_(P@X@P); W=om@Z+Z@om; st=np.zeros(V)
        for (x,y) in b: B=2*G[x,y].real; st[x]+=B; st[y]+=B
        a=np.trace(Z).real/2; bb=(np.diag(Z).real*st).sum()/2; ir=max(ir,np.trace(G.T@W).real/(2*np.sqrt(a*bb)))
    print("RESULT arrays",dims,"needed/allowed with the exact bond energies %.4f, with the star bound %.4f, violations %d; lowest eigenvalue of Omega^2-W0 %.1e; first order without field %.4f (price divided by 1.3 is violated: %s)"%(mx,mxf,viol,gd,ir,ir*1.3>1),flush=True); guard()
print("END rss MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
