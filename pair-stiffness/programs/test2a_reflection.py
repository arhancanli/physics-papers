"""Test 2a. Written from the statements, independently of test1a.
(a) Theorem 4.1 in discrete time, several modes per block, all step orders; (b) the reflection step (4.13) for every pair of planes, with
the plain mirror image of the data, and with a wrong mirror image that conjugates h (control: the trace is then not real);
(c) adversarial search; (d) controls: non-covariant difference, charge e instead of 2e in the difference, background without flux pi;
(e) Lemma 5.1 for one slot W = F G F^*.   Time: some minutes.   usage: python3 test2a_reflection.py [seed]"""
import numpy as np, itertools, sys, resource, time
from scipy.optimize import minimize
def mem(): 
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>550: print("FAIL memory",m); sys.exit(1)
    return m
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 7); t0=time.time(); ok=True
def jw(n):
    out=[]
    for i in range(n):
        idx=np.arange(2**n); bit=(idx>>i)&1; src=idx[bit==1]
        sg=(-1.)**np.array([bin(x&((1<<i)-1)).count('1') for x in src])
        m=np.zeros((2**n,2**n)); m[src^(1<<i),src]=sg; out.append(m)
    return out
class Sys:
    def __init__(s,dims,m,flux=True):
        s.dims,s.m=dims,m; s.bl=list(itertools.product(*[range(l) for l in dims])); s.id={b:i for i,b in enumerate(s.bl)}
        s.V=len(s.bl); s.eps=[(-1)**sum(b) for b in s.bl]; s.c=jw(s.V*m); s.dim=2**(s.V*m); s.bonds=[]; s.bid={}
        for b in s.bl:
            for mu,l in enumerate(dims):
                nb=list(b); nb[mu]=(b[mu]+1)%l
                sg=(-1)**sum(b[:mu])*((-1)**(l//2-1) if b[mu]==l-1 else 1) if flux else 1
                s.bid[(b,mu)]=len(s.bonds); s.bonds.append((s.id[b],s.id[tuple(nb)],sg))
        s.nb=len(s.bonds)
        # block map beta(c)=c^* Pi as conjugation with an orthogonal U
        f=jw(m); D=2**m; Pi=np.diag([(-1.)**bin(x).count('1') for x in range(D)]); U=np.zeros((D,D)); full=np.zeros(D); full[D-1]=1; vac=np.zeros(D); vac[0]=1
        for x in range(D):
            a=[i for i in range(m) if x>>i&1]; v=vac.copy(); w=full.copy()
            for i in reversed(a): v=f[i].T@v; w=Pi@f[i]@w
            U+=np.outer(w,v)
        assert np.allclose(U@U.T,np.eye(D)) and all(np.allclose(U@q@U.T,q.T@Pi) for q in f)
        s.U,s.D=U,D; s.even=np.array([[1. if (bin(x^y).count('1')%2==0) else 0. for x in range(D)] for y in range(D)])
    def mode(s,B,a): return s.c[B*s.m+a]
    def Gall(s,G):
        M=np.ones((1,1)); Go=s.U@G@s.U.T
        for B in range(s.V): M=np.kron(G if s.eps[B]==1 else Go,M)   # mode 0 = lowest bit
        return M
    def psi(s,B,a,t):
        q=s.mode(B,a)
        if t==1: return q.T if s.eps[B]==1 else q
        return q if s.eps[B]==1 else -q.T
    def hop(s,a,t,g,A):
        M=np.eye(s.dim,dtype=complex)
        for (B,Bp,sg),x in zip(s.bonds,A):
            e,o,ph=(B,Bp,x) if s.eps[B]==1 else (Bp,B,-x)
            M=M+g*sg*np.exp(.5j*t*ph)*(M@s.psi(e,a,t))@s.psi(o,a,t)
        return M
    def vfield(s,A,h,q=1.):   # v=D_A^* h; q=0: non covariant, q=.5: charge e
        v=np.zeros(s.V,complex)
        for (B,Bp,_),x,z in zip(s.bonds,A,h): v[B]+=z; v[Bp]-=np.exp(-1j*q*x)*z
        return v
def pf(W,S):
    if not S: return 1.
    return sum((-1)**(j-1)*W[S[0],S[j]]*pf(W,S[1:j]+S[j+1:]) for j in range(1,len(S)))
def Tval(s,st,w,A,h,q=1.):
    """st: list (step n first = latest) of (a,t,g,Gfull). w antisymmetric n x n, index = position (0 = latest); X_B = eps sum_{k later l} g g w psi psi"""
    n=len(st); v=s.vfield(A,h,q); ch=[]
    for B in range(s.V):
        W=np.zeros((n,n),complex)
        for i in range(n):
            for j in range(n):
                if i!=j and st[i][1]==st[j][1]:
                    lower=(st[i][1]==-1)==(s.eps[B]==1); W[i,j]=s.eps[B]*st[i][2]*st[j][2]*w[i,j]*(np.conj(v[B]) if lower else v[B])
        l=[]
        for r in range(0,n+1,2):
            for S in itertools.combinations(range(n),r):
                p=pf(W,S)
                if p!=0: l.append((S,p))
        ch.append(l)
    combos=[]
    for tup in itertools.product(*ch):
        seq=[(k,B) for B in range(s.V) for k in tup[B][0]]; inv=sum(1 for i in range(len(seq)) for j in range(i+1,len(seq)) if seq[i][0]>seq[j][0])
        cf=(-1)**inv*np.prod([x[1] for x in tup]); combos.append(([tuple(B for B in range(s.V) if k in tup[B][0]) for k in range(n)],cf))
    VG=[s.hop(a,t,g,A)@G for a,t,g,G in st]
    def step(k,pat):
        M=VG[k]
        for B in reversed(pat): M=s.psi(B,st[k][0],st[k][1])@M
        return M
    def rec(k,P,cs):
        gr={}
        for c in cs: gr.setdefault(c[0][k],[]).append(c)
        tot=0
        for pat,sub in gr.items():
            M=step(k,pat)
            if k==n-1: tot+=sum(c[1] for c in sub)*(np.trace(M) if P is None else np.sum(P*M.T))
            else: tot+=rec(k+1,M if P is None else P@M,sub)
        return tot
    return rec(0,None,combos)
def w2(st,w): return sum(st[i][2]*st[j][2]*w[i,j]**2 for i in range(len(st)) for j in range(len(st)) if st[i][1]==st[j][1])
def rev(A,h): return -A,-np.exp(-1j*A)*h
def mirror(s,A,h,mu,j,side,conj=False):
    L=s.dims[mu]; left={b for b in s.bl if (b[mu]-j-1)%L<L//2}; keep=left if side=='l' else set(s.bl)-left
    r=lambda b: tuple((2*j+1-x)%L if i==mu else x for i,x in enumerate(b)); A2=np.zeros(s.nb); h2=np.zeros(s.nb,complex); hp=0
    for (b,nu),i in s.bid.items():
        e=list(b); e[nu]=(b[nu]+1)%s.dims[nu]; e=tuple(e); ib,ie=b in keep,e in keep
        if (ib!=ie): hp+=abs(h[i])**2; continue
        if ib: A2[i],h2[i]=A[i],h[i]
        else:   # image of bond i under r lies in keep
            if nu!=mu: k=s.bid[(r(b),nu)]; a,z=A[k],h[k]
            else: k=s.bid[(r(e),nu)]; a,z=rev(A[k],h[k])   # stored orientation r(e)->r(b); need r(b)->r(e)
            A2[i],h2[i]=a,(np.conj(z) if conj else z)
    return A2,h2,hp
def data(s,types,modes,x=None):
    st=[]; n=len(types)
    for t,a in zip(types,modes):
        G=(np.eye(s.D)+.7*rng.normal(size=(s.D,s.D)))*s.even
        st.append((a,t,abs(rng.normal())*.8+.1,s.Gall(G)))
    w=rng.normal(size=(n,n)); return st,w-w.T
print("--- (a),(b): random data; ratio=|T|/(Z exp) must be <=1; refl=|T|^2/(T^l T^r exp) must be <=1; bad mirror: T^l not real/negative",flush=True)
for dims,m,types,modes,trials in (((2,),2,(1,-1,1,-1,1,-1),(0,0,1,1,1,0),25),((2,),3,(1,1,-1,-1),(0,1,2,0),20),((2,),2,(1,1,1,1,-1,-1),(0,1,0,1,0,1),20),
                                  ((4,),2,(1,-1,1,-1),(0,0,1,1),1),((2,2),2,(1,-1,-1,1),(0,0,1,1),1)):
    s=Sys(dims,m); mr=0; mf=0; im=0; badim=0; neg=0
    for _ in range(trials):
        st,w=data(s,types,modes); A=rng.uniform(-2*np.pi,2*np.pi,s.nb); W=w2(st,w); h=(rng.normal(size=s.nb)+1j*rng.normal(size=s.nb))*rng.choice([.3,1.])/np.sqrt(W+1e-9)
        Z=Tval(s,st,w,0*A,0*h).real; T=Tval(s,st,w,A,h); mr=max(mr,abs(T)/(Z*np.exp(W*(abs(h)**2).sum()/4)))
        for mu,L in enumerate(dims):
            for j in range(L//2):
                Tl,Tr=[Tval(s,st,w,*mirror(s,A,h,mu,j,sd)[:2]) for sd in 'lr']; hp=mirror(s,A,h,mu,j,'l')[2]
                im=max(im,abs(Tl.imag)/abs(Tl),abs(Tr.imag)/abs(Tr)); neg+=(Tl.real<0)+(Tr.real<0); mf=max(mf,abs(T)**2/(Tl.real*Tr.real*np.exp(W*hp/2)))
        if dims!=(2,) :
            Tb=Tval(s,st,w,*mirror(s,A,h,0,0,'l',conj=True)[:2]); badim=max(badim,abs(Tb.imag)/abs(Tb))
    print(f"dims={dims} m={m} types={types} trials={trials}: max ratio={mr:.6f} max refl={mf:.6f} imag(T^l)={im:.1e} negative={neg} wrong mirror imag={badim:.2e}",flush=True); mem(); ok=ok and mr<=1+1e-9 and mf<=1+1e-9 and im<1e-9 and neg==0 and (dims==(2,) or badim>1e-3)
print("--- (c),(d): adversarial on torus (2,), R=ln(|T|/Z)/(W|h|^2/4) must be <=1 for the theorem; controls must exceed 1",flush=True)
def adv(s,types,modes,q,starts,it=60,ref=None):
    n=len(types); ne=int(s.even.sum()); ev=np.argwhere(s.even>0); best=-9
    def f(x):
        i=0; st=[]
        for k in range(n):
            G=np.zeros((s.D,s.D)); G[ev[:,0],ev[:,1]]=x[i:i+ne]; i+=ne; st.append((modes[k],types[k],np.exp(np.clip(x[i],-3,1)),s.Gall(G))); i+=1
        w=np.zeros((n,n)); iu=np.triu_indices(n,1); w[iu]=x[i:i+len(iu[0])]; w=w-w.T; i+=len(iu[0])
        A=x[i:i+s.nb]; h=x[i+s.nb:i+2*s.nb]+1j*x[i+2*s.nb:i+3*s.nb]; W=w2(st,w); e=W*(abs(h)**2).sum()/4
        Z=Tval(s,st,w,0*A,0*h).real
        if Z<1e-9 or e<1e-7: return 0.
        return -np.log(abs(Tval(s,st,w,A,h,q))/Z+1e-300)/(e if ref is None else 1.)
    N=n*(ne+1)+n*(n-1)//2+3*s.nb
    for _ in range(starts):
        x=rng.normal(size=N)*.4
        for k in range(n): x[k*(ne+1):k*(ne+1)+ne]+=(ev[:,0]==ev[:,1])*1.
        r=minimize(f,x,method='L-BFGS-B',options=dict(maxiter=it)); best=max(best,-r.fun)
    return best
s=Sys((2,),2); ty,mo=(1,1,-1,-1),(0,1,1,0)
for q,nm in ((1.,'theorem (2e, covariant)'),(0.,'CONTROL non-covariant'),(.5,'CONTROL charge e in the difference')):
    b=adv(s,ty,mo,q,5); print(f"{nm}: largest R={b:.5f}",flush=True); ok=ok and (b<=1+1e-6 if q==1. else b>1.01)
print("--- (d) background without flux pi, torus (2,2), h=0: ln(Z(A)/Z(0)) must be <=0 with flux pi, control must be >0",flush=True)
for fl in (True,False):
    s=Sys((2,2),2,flux=fl); mx=-9
    for _ in range(4):
        G=np.diag([1.,.4,.4,1.])+.3*rng.normal(size=(4,4)); G=(G+G.T)*s.even; st=[(a,t,.8,s.Gall(G)) for a,t in zip((0,1,1,0),(1,1,-1,-1))]; w=np.zeros((4,4)); h=np.zeros(s.nb,complex)
        Z=Tval(s,st,w,0*h.real,h).real
        for k in range(6):
            A=2*np.pi*rng.integers(0,2,s.nb).astype(float) if k else 2*np.pi*np.array([1. if (mu==1 and b[0]==1) else 0. for (b,mu) in s.bid])
            mx=max(mx,np.log(abs(Tval(s,st,w,A,h))/abs(Z)))
    print(f"flux pi background={fl}: largest ln Z(A)/Z(0)={mx:.5f}",flush=True); ok=ok and (mx<1e-9 if fl else mx>.01)
print("--- (e) slot bound (Lemma 5.1): R=[ln norm W_h(A) - ln norm W_0(0)]/(kappa|h|^2/2) <=1",flush=True)
def slot(s,x,q=1.):
    D=s.D; ev=np.argwhere(s.even>0); ne=len(ev); Gs=[]
    for k in range(3): G=np.zeros((D,D)); G[ev[:,0],ev[:,1]]=x[k*ne:(k+1)*ne]; Gs.append(s.Gall(G))
    i=3*ne; g1,g2,w=np.exp(np.clip(x[i],-3,1)),np.exp(np.clip(x[i+1],-3,1)),x[i+2]; i+=3; A=x[i:i+s.nb]; h=x[i+s.nb:i+2*s.nb]+1j*x[i+2*s.nb:i+3*s.nb]
    def F(A,v):
        L=Gs[0]@s.hop(0,1,g1,A)@Gs[1]; R=s.hop(1,1,g2,A)@Gs[2]; tot=0
        for S in itertools.product((0,1),repeat=s.V):
            idx=[B for B in range(s.V) if S[B]]; r=len(idx)
            if r and not np.any(v): continue
            cf=(-1)**(r*(r-1)//2)*np.prod([s.eps[B]*g1*g2*w*(v[B] if s.eps[B]==1 else np.conj(v[B])) for B in idx]) if r else 1.
            M1=Gs[0]; M2=np.eye(s.dim)
            for B in idx: M1=M1@s.psi(B,0,1); M2=M2@s.psi(B,1,1)
            tot=tot+cf*(M1@(HA@Gs[1]))@(M2@R)
        return tot
    HA=s.hop(0,1,g1,A); Fh=F(A,s.vfield(A,h,q)); HA=s.hop(0,1,g1,0*A); F0=F(0*A,np.zeros(s.V,complex))
    n1=np.linalg.eigvalsh(Fh.conj().T@Fh)[-1]; n0=np.linalg.eigvalsh(F0.conj().T@F0)[-1]
    return np.log(n1/n0),2*g1*g2*w*w*(abs(h)**2).sum()/2
def F1(s,q,starts,it):
    ne=int(s.even.sum()); ev=np.argwhere(s.even>0); best=-9
    for _ in range(starts):
        x=rng.normal(size=3*ne+3+3*s.nb)*.35
        for k in range(3): x[k*ne:(k+1)*ne]+=(ev[:,0]==ev[:,1])*np.where((ev[:,0]==0)|(ev[:,0]==3),1.,.4)
        x[3*ne+2]+=1
        def f(y):
            a,b=slot(s,y,q); return 0. if b<1e-6 else -a/b
        best=max(best,-minimize(f,x,method='L-BFGS-B',options=dict(maxiter=it)).fun)
    return best
s=Sys((2,),2); b1,b0=F1(s,1.,6,60),F1(s,0.,4,60); print(f"torus (2,): theorem {b1:.5f}; CONTROL non-covariant {b0:.5f}",flush=True); ok=ok and b1<=1+1e-6 and b0>1.01
s=Sys((4,),2); ne=8; mx=-9
for _ in range(12):
    x=rng.normal(size=3*ne+3+3*s.nb)*.4; ev=np.argwhere(s.even>0)
    for k in range(3): x[k*ne:(k+1)*ne]+=(ev[:,0]==ev[:,1])*np.where((ev[:,0]==0)|(ev[:,0]==3),1.,.3)
    a,b=slot(s,x); mx=max(mx,a/b)
print(f"torus (4,): random, largest R={mx:.5f}",flush=True)
ok=ok and mx<=1+1e-6; print("RESULT "+("ok" if ok else "FAILED")); sys.exit(0 if ok else 1)
