"""Test 3a. Written from the statements, independently of the other programs.
A. Corollary 2.3: the lowest eigenvalue of the covariant Laplacian for A_1 = eps cos(q.y+alpha).  B. The comparison (8.3) of the
averaging kernel with the covariant Laplacian and the counting bound (6.7).  C. The constants J_0, Delta of blocks by the spectral
decomposition, with the two controls of Section 10.  D. The infrared bound (7.10) for the XX chain in infinite volume, which is
solvable (Lieb, Schultz, Mattis).  E. The identity (7.3)."""
import numpy as np, itertools, resource, sys
np.set_printoptions(precision=4, suppress=True, linewidth=150)
rng=np.random.default_rng(5); ok=True
def mem(): 
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>900: print("FAILED memory",m); sys.exit(1)
    return m

# ---- A. Corollary 2: l_1 of the charge-2e Laplacian for A_1 = eps cos(q y + alpha), q along direction 2
def l1_wave(L,m,eps,al):
    q=2*np.pi*m/L; y=np.arange(L); best=9
    S=np.roll(np.eye(L),1,axis=1); lap=2*np.eye(L)-S-S.T
    for k in 2*np.pi*np.arange(-(L//2),L//2)/L:
        if abs(k)>2.2*eps+2*np.pi/L: continue
        best=min(best,np.linalg.eigvalsh(lap+np.diag(2-2*np.cos(k-eps*np.cos(q*y+al))))[0])
    return best
print("A. min over L,m,alpha of l_1/eps^2 (Corollary 2.3: >= 1/pi^2 = %.4f for eps <= |q|/10)"%(1/np.pi**2))
for r in [.05,.2,.5,1,2,4,8,16]:
    v=[]
    for L,m in [(24,1),(24,3),(48,1),(48,6),(96,1),(96,2)]:
        eps=r*2*np.pi*m/L
        if eps<1.2:
            for al in (0,.7): v.append(l1_wave(L,m,eps,al)/eps**2)
    if v: print("   eps/|q|=%5.2f  min l1/eps^2=%.4f"%(r,min(v))); ok=ok and (r>1 or min(v)>=1/np.pi**2)

# ---- B. Corollary 6: flat Fejer average against the covariant Laplacian, d=2
def torus(L,a0,rng):
    V=L*L; idx=lambda x,y:(x%L)*L+(y%L); Lap=np.zeros((V,V),complex)
    for x in range(L):
        for y in range(L):
            for dx,dy in((1,0),(0,1)):
                i,j=idx(x,y),idx(x+dx,y+dy); A=a0*rng.uniform(-1,1)
                Lap[i,i]+=1;Lap[j,j]+=1;Lap[i,j]-=np.exp(1j*A);Lap[j,i]-=np.exp(-1j*A)
    return Lap
def fejer(L,R):
    V=L*L; T=np.zeros((V,V))
    for x in range(L):
        for y in range(L):
            v=np.zeros(V)
            for i in range(R):
                for j in range(R): v[((x+i)%L)*L+(y+j)%L]+=1
            T+=np.outer(v,v)
    return T/R**4
print("B. T_R <= C/(1+R^2 Lap_A): smallest C; and split loss T <= 2pTp+2p'Tp' (min eigenvalue)")
L=16
for R in (2,4,8):
    T=fejer(L,R)
    for a0R in (0,.5,2,8):
        La=torus(L,a0R/R,rng); e,u=np.linalg.eigh(La); s=u@np.diag((1+R*R*e)**.5)@u.conj().T
        C=np.linalg.eigvalsh(s@T@s)[-1]
        p=u[:,e<=.3]@u[:,e<=.3].conj().T; q=np.eye(L*L)-p
        mv=np.linalg.eigvalsh(2*p@T@p+2*q@T@q-T)[0]; print("   R=%d a0R=%.1f  C=%.2f  splitting holds: %s"%(R,a0R,C,mv>-1e-12)); ok=ok and mv>-1e-12 and (a0R>.5 or C<62)
print("   counting: max N(l<=kap^2)/(kap^2 V+1) over random A:",max(np.sum(np.linalg.eigvalsh(torus(L,a,rng))<=k*k)/(k*k*L*L+1) for a in (0,.3,1,3.1) for k in (.1,.3,.6,1,2)))

# ---- C. constants J0, Delta of blocks: attractive site (control 1) and the 5-site block with other U, contact weights (control 2)
def fock(n):
    Z=np.diag([1.,-1.]);a=np.array([[0,1.],[0,0]]);I=np.eye(2);out=[]
    for i in range(n):
        M=np.array([[1.]])
        for j in range(n): M=np.kron(M,Z if j<i else a if j==i else I)
        out.append(M)
    return out
def block(Tm,U,om):
    n=len(om); c=fock(2*n); up=c[:n]; dn=c[n:]; dim=4**n; one=np.eye(dim)
    k=np.zeros((dim,dim))
    for s in (up,dn):
        for x in range(n):
            for y in range(n):
                if Tm[x,y]: k-=Tm[x,y]*s[x].T@s[y]
    for x in range(n): k+=U*(up[x].T@up[x]-.5*one)@(dn[x].T@dn[x]-.5*one)
    N=np.rint(np.diag(sum(m.T@m for m in c))).astype(int)
    ev=[];
    for m in range(2*n+1):
        ii=np.where(N==m)[0]; e,u=np.linalg.eigh(k[np.ix_(ii,ii)]); ev.append((e,u,ii))
    e0=min(e[0] for e,_,_ in ev); low=[(m,e[0]-e0) for m,(e,_,_) in enumerate(ev) if e[0]-e0<1e-9]
    gap=min(x for e,_,_ in ev for x in e-e0 if x>1e-9)
    if len(low)!=2 or low[1][0]-low[0][0]!=2 or low[0][0]%2: return None
    nm=low[0][0]; f=[]
    for m in (nm,nm+2):
        e,u,ii=ev[m]
        if len(e)>1 and e[1]-e[0]<1e-9: return None
        v=np.zeros(dim); v[ii]=u[:,0]; f.append(v)
    fm,fp=f; a=[sum(om[x]*s[x] for x in range(n)) for s in (up,dn)]; cr=[x.T for x in a]
    E=[];W=[]
    for m in (nm-1,nm+1,nm+3):
        if 0<=m<=2*n: e,u,ii=ev[m]; w=np.zeros((dim,len(e))); w[ii]=u; E.append(e-e0); W.append(w)
    E=np.concatenate(E); W=np.hstack(W); K=1/(E[:,None]+E[None,:])
    amp=lambda l,i,j,r:(l@i@W)*(W.T@(j@r))
    J=0;Dl=0
    for i,j in itertools.product(range(2),range(2)):
        r=amp(fp,cr[i],cr[j],fm); J+=r@K@r; r=amp(fm,a[i],a[j],fp); J+=r@K@r
        for (x,y) in ((cr[i],a[j]),(a[i],cr[j])):
            z=.5*(amp(fp,x,y,fp)-amp(fm,x,y,fm)); Dl+=z@K@z
    return nm,gap,J,4*Dl/J if J>1e-12 else np.inf
sh=lambda r:"N_-=%d gap=%.6f J0=%.6f Delta=%.6f"%r
r1=block(np.zeros((1,1)),-2.,[1.]); print("C. single attractive site, U=-2:",sh(r1),"  (by hand: J0=4/|U|, Delta=1)"); ok=ok and abs(r1[2]-2)+abs(r1[3]-1)<1e-9
def T5(t): 
    T=np.zeros((5,5))
    for x,y,v in((0,1,1),(0,3,1),(1,3,t),(0,2,-1),(0,4,-1),(2,4,-t)): T[x,y]=T[y,x]=v
    return T
r2=block(T5(.365),1.2,[1,.5,.5,.5,.5]); r3=block(T5(.365),1.2,[1.,0,0,0,0]); print("   main example:",sh(r2)); print("   same block, contact through the apex only (control):",sh(r3)); ok=ok and abs(r2[2]-17.631797)+abs(r2[3]-.977148)<2e-6 and r3[3]>1.0075
cnt=0
for U in (1.2,-.5,-2.,-4.):
    for t in (.365,1.):
        for w in ((1,0,0,0,0),(1,.5,.5,.5,.5),(0,1,1,1,1)):
            r=block(T5(t),U,list(map(float,w)))
            if r: print("   U=%5.1f t'=%.3f w=%s: N_-=%d gap=%.4f J0=%.4f Delta=%.4f"%(U,t,w,*r)); cnt+=r[3]>1+1e-9
print("   entries of class M with Delta>1:",cnt)

# ---- D. Proposition 5(d) in a solvable infinite system: XX chain, H=-sum(S1S1+S2S2), S(q)<=1/2 sqrt(C_q/E_q)
def ss(r): # <S1_0 S1_r> infinite chain, half filling; G_{ij}=<(c+_i - c_i)(c+_j + c_j)>
    g=lambda n:(0. if n==0 else 2*np.sin(np.pi*n/2)/(np.pi*n))
    M=np.array([[g(j-i+1) for j in range(r)] for i in range(r)]); 
    with np.errstate(all='ignore'): sg,ld=np.linalg.slogdet(M)      # some libraries raise floating-point flags here; finiteness is checked below
    return np.exp(ld)/4 if sg else 0.
Rm=400; c=np.array([.25]+[ss(r) for r in range(1,Rm)]); rho=c[1]; rho3=1/np.pi**2; ok=ok and bool(np.all(np.isfinite(c))) and abs(rho-1/(2*np.pi))<1e-12
print("D. nn <S1S1>=%.5f (1/(2 pi)=%.5f); XX chain, infinite volume: S(q) against 1/2 sqrt(C_q/E_q)"%(rho,1/(2*np.pi)))
for q in (np.pi,2.5,2.,1.5,1.,.5,.2,.1):
    w=(1-np.arange(Rm)/Rm); S=c[0]+2*np.sum((w*c*np.cos(q*np.arange(Rm)))[1:]); Cq=2*rho+2*np.cos(q)*rho3
    bd=.5*np.sqrt(Cq/(2-2*np.cos(q))); print("   q=%.2f S=%.4f bound=%.4f"%(q,S,bd)); ok=ok and S<=bd

# ---- E. minimal energy density => ground state: Re w(Y*[H,Y]) = w(L(H)), L(X)=Y*XY-(Y*Y X+X Y*Y)/2
n=8;H=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));H=H+H.conj().T;Y=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
r=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n));r=r@r.conj().T;r/=np.trace(r);Ys=Y.conj().T
e5=abs(np.trace(r@Ys@(H@Y-Y@H)).real-np.trace(r@(Ys@H@Y-.5*(Ys@Y@H+H@Ys@Y))).real); print("E. identity holds:",e5<1e-12); ok=ok and e5<1e-12
mem(); print("RESULT "+("ok" if ok else "FAILED")); sys.exit(0 if ok else 1)
