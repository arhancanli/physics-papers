# Tests in floating point (they can refute, they prove nothing); no code shared with small_systems.py.
# usage: exact_small.py geometry | drift | cells K (K=0..2) | wells K (K=0..6) | ring K | ladder K (K=0..3)
#   geometry of the box; drift in Lemma 6.3; one plaquette in the variables (2.2) against (2.3); Table 1; response of one and of two plaquettes
import numpy as np, itertools, resource, sys
import scipy.sparse as sp, scipy.sparse.linalg as sla
PART=sys.argv[1]; CASE=int(sys.argv[2]) if len(sys.argv)>2 else 0
rng=np.random.default_rng(7); bad=0
def rep(n,c,*v):
    global bad; bad+=(not c); print(('ok   ' if c else 'BAD  ')+n,*[(f'{x:.6g}' if isinstance(x,(float,np.floating)) else x) for x in v]); sys.stdout.flush()
# ---------- 1. lattice geometry of the free box
def box(N):
    S=[c for c in itertools.product(range(N),repeat=3)]; si={c:i for i,c in enumerate(S)}; B=[];P=[]
    e=np.eye(3,dtype=int); add=lambda c,i: tuple(np.array(c)+e[i])
    for c in S:
        for i in range(3):
            if add(c,i) in si: B.append((c,i))
    bi={b:k for k,b in enumerate(B)}; d0=np.zeros((len(B),len(S)))
    for k,(c,i) in enumerate(B): d0[k,si[add(c,i)]]+=1; d0[k,si[c]]-=1
    R=[]
    for c in S:
        for i in range(3):
            for j in range(i+1,3):
                if add(add(c,i),j) in si:
                    r=np.zeros(len(B)); r[bi[(c,i)]]+=1; r[bi[(add(c,i),j)]]+=1; r[bi[(add(c,j),i)]]-=1; r[bi[(c,j)]]-=1; R.append(r); P.append((c,i,j))
    return S,B,P,d0,np.array(R)
if PART=='geometry':
    w0=[];sup=[];mx=[]
    for N in [2,3,4]:
        S,B,P,d0,d1=box(N); k2=8*np.sin(np.pi/2/N)**2
        ev=np.linalg.eigvalsh(d1.T@d1); zero=(ev<1e-9).sum(); w0.append(abs(ev[ev>1e-9][0]-k2)); mx.append(np.linalg.eigvalsh(d0@d0.T)[-1])
        rep(f'1 N={N}: closed 1-forms are exact (dim {zero} = V-1), smallest transverse mode = kappa_N^2',zero==len(S)-1 and w0[-1]<1e-9,ev[ev>1e-9][0])
        psi=np.array([np.sin(np.pi*(c[0]+1)/N)*np.sin(np.pi*(c[1]+1)/N) if (i,j)==(0,1) else 0. for c,i,j in P]); eta=d1.T@psi; eta/=np.linalg.norm(eta)
        rep('  eta: d*eta=0, eigenvector, sup|d eta|^2 <= 4 kappa^2/N^3',np.abs(d0.T@eta).max()<1e-12 and np.linalg.norm(d1.T@(d1@eta)-k2*eta)<1e-9 and (d1@eta).__abs__().max()**2<=4*k2/N**3+1e-12,(np.abs(d1@eta).max()**2)/(4*k2/N**3))
    rep('  d d* <= 12',max(mx)<=12,max(mx))
    S,B,P,d0,d1=box(4); nY=(np.abs(d1)>0).sum(0).max(); D=[]
    bp=[set(np.nonzero(d1[:,b])[0]) for b in range(len(B))]; pb=[set(np.nonzero(d1[p])[0]) for p in range(len(P))]
    for b in range(len(B)):
        bs={b}|set().union(*[pb[p] for p in bp[b]]); D.append((bs,bp[b]))
    rep('  supports: Y,N 5; X<=6; D<=17; bond in <=4 Y, 2 X, 13 D; plaquette in <=4 D',nY==4 and max(len(x)+len(y) for x,y in D)==17 and max(sum(b in x for x,_ in D) for b in range(len(B)))==13 and max(sum(p in y for _,y in D) for p in range(len(P)))==4 and (np.abs(d0)>0).sum(0).max()==6)
# ---------- 2. drift of the supermartingale of Lemma 6.3, correlated motion with the true K_X, random stopped sets
S,B,P,d0,d1=box(3); nb=len(B)
def drift(k,u,lam,trials=20000,corr=True):
    worst=-1e9
    for tr in range(trials):
        X=rng.random(len(S))<rng.random(); K=np.eye(nb)+2*u*(d0[:,X]@d0[:,X].T)
        a=rng.uniform(-np.pi,np.pi,nb)*rng.choice([.02,.3,1.]); 
        if tr%3==0: a=np.sign(rng.standard_normal(nb))*np.arccos(np.clip(rng.uniform(-1,1)+.1*rng.standard_normal(nb),-1,1))
        r=rng.random(); typ=np.where(rng.random(nb)<rng.choice([0,.5,1]),2,0); stopped=(typ==2)&(rng.random(nb)<r)
        t=rng.uniform(0,8); f=k*np.tanh(k*t); fp=k*k-f*f
        g1=np.where(typ==2,-k*lam*np.sin(a),f*lam*np.sin(a)); g2=np.where(typ==2,-k*lam*np.cos(a),f*lam*np.cos(a))
        mdt=np.where(typ==2,-k*(1+4*u)/2,fp*lam*(1-np.cos(a))+f/2)
        g1[stopped]=0; g2[stopped]=0; mdt[stopped]=0
        L=mdt.sum()+(g1@K@g1-np.diag(K)@g2)/(2*lam)-lam*(1-np.cos(a)).sum()
        worst=max(worst,L/lam)
    return worst
kk=lambda u,lam:(-(1+4*u)/(2*lam)+np.sqrt((1+4*u)**2/(4*lam**2)+4*(1+24*u)))/(2*(1+24*u))
if PART=='drift':
    ws=[drift(kk(u,lam),u,lam) for u,lam in [(0,3.),(.02,3.),(.02,50.),(.3,10.),(3.,10.)]]
    rep('2 drift <= 0 (max over 1e5 random states, u up to 3)',max(ws)<=1e-12,max(ws))
    rep('  control: k with 1 instead of 1+24u is refused',drift(kk(0,50.),.3,50.)>1e-6)
# ---------- 3. exact diagonalisation: Coulomb-type representation, sinc grid for every transverse mode
def graph(name):
    if name=='ring': d0=np.array([[-1,1,0,0],[0,-1,1,0],[0,0,-1,1],[1,0,0,-1]],float); d1=np.array([[1,1,1,1.]])
    if name=='ladder':                       # sites 0 1 2 / 3 4 5
        b=[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]; d0=np.zeros((7,6)); 
        for k,(x,y) in enumerate(b): d0[k,x]=-1; d0[k,y]=1
        d1=np.array([[1,0,-1,0,-1,1,0],[0,1,0,-1,0,-1,1.]])
    assert np.abs(d1@d0).max()==0; return d0,d1
def solve(name,e2,U,J,h=0.,cut=2,qmax=5.,ng=17,nev=3,gauge=True,twist=None,wb=None):
    d0,d1=graph(name); V=d0.shape[1]; ev,W=np.linalg.eigh(d1.T@d1); T=W[:,ev>1e-9]; k2=ev[ev>1e-9]
    r=np.arange(-cut,cut+1); ch=np.array([c for c in itertools.product(r,repeat=V-1) if abs(sum(c))<=cut]); ch=np.c_[ch,-ch.sum(1)]
    key={tuple(c):i for i,c in enumerate(ch)}; Li=np.linalg.pinv(d0.T@d0)
    diag=U*(ch**2).sum(1)+(e2/2*np.einsum('ij,jk,ik->i',ch,Li,ch) if gauge else 0)
    if gauge:
        q=np.linspace(-qmax,qmax,ng); dq=q[1]-q[0]; I=np.arange(ng); dd=I[:,None]-I[None]
        Tk=np.where(dd==0,np.pi**2/3,2.*(-1.)**dd/np.where(dd==0,1,dd)**2)/dq**2*e2/2
        grids=np.meshgrid(*[q]*len(k2),indexing='ij'); Vq=sum(k2[i]*g**2 for i,g in enumerate(grids))/(2*e2); sh=(ng,)*len(k2)
    else: Vq=np.zeros(1); grids=[np.zeros(1)]*len(k2); sh=(1,)*len(k2); Vq=Vq.reshape(sh); grids=[g.reshape(sh) for g in grids]; Tk=np.zeros((1,1))
    G=int(np.prod(sh)); hp=[];ph=[]
    eta=T[:,0] if twist is None else twist
    for b in range(d0.shape[0]):
        tgt=[key.get(tuple((c+d0[b]).astype(int)),-1) for c in ch]; j=np.array([i for i,t in enumerate(tgt) if t>=0]); t=np.array([t for t in tgt if t>=0])
        hp.append(sp.csr_matrix((np.ones(len(j)),(t,j)),shape=(len(ch),)*2)); ph.append(np.exp(-1j*(sum(T[b,i]*g for i,g in enumerate(grids))+h*eta[b])).ravel())
    hpT=[x.T.tocsr() for x in hp]; Dg=(diag[:,None]+Vq.ravel()[None])
    def mv(x):
        x=x.reshape(len(ch),G); y=Dg*x
        z=x.reshape((len(ch),)+sh)
        if gauge:
            for i in range(len(k2)): y=y+np.moveaxis(np.tensordot(z,Tk,axes=(i+1,0)),-1,i+1).reshape(len(ch),G)
        for A,At,p,wt in zip(hp,hpT,ph,wb if wb is not None else [1.]*len(hp)): y=y-J*wt/2*((A@x)*p+At@(x*p.conj()))
        return y.ravel()
    n=len(ch)*G; op=sla.LinearOperator((n,n),matvec=mv,dtype=complex)
    v0=np.zeros((len(ch),G),complex); v0[key[(0,)*V]]=np.exp(-Vq.ravel()); v0+=1e-3*rng.standard_normal(v0.shape)
    w,v=sla.eigsh(op,k=nev,which='SA',v0=v0.ravel(),tol=1e-10,ncv=max(4*nev,30)); o=np.argsort(w); return dict(w=w[o],v=v[:,o],mv=mv,q=grids[0].ravel(),shape=(len(ch),G),k2=k2[0],ch=ch,ph=ph,hp=hp,n=n,kmax=np.linalg.eigvalsh(d0.T@d0)[-1],kmin=np.linalg.eigvalsh(d0.T@d0)[1])
# 3a  unitary gauge theta=0: grid in A in (-pi,pi]^4 with v = dk, translations; 8th-order differences
WB=np.array([1.,.9,.75,.6])      # unequal couplings J_b: no degenerate levels
def unitary(e2,U,J,n,xmax=7.):
    c=np.array([-205/72,8/5,-1/5,8/315,-1/560]); dl=2*np.pi/n; g=np.stack(np.meshgrid(*[np.arange(n)]*4,indexing='ij'),-1).reshape(-1,4); a=g*dl-np.pi
    vs=range(-3,4); lab=-np.ones((n**4,7),dtype=np.int64); rows=[]
    for iv,v in enumerate(vs):
        ok=np.abs(a.sum(1)+2*np.pi*v)<=xmax; rows.append((np.nonzero(ok)[0],iv))
    cnt=0
    for r,iv in rows: lab[r,iv]=np.arange(cnt,cnt+len(r)); cnt+=len(r)
    G=np.concatenate([g[r] for r,_ in rows]); Vv=np.concatenate([np.full(len(r),iv) for r,iv in rows]); x=G.sum(1)*dl-4*np.pi+2*np.pi*(Vv-3)
    Dg=x**2/(2*e2)-J*np.cos(G*dl-np.pi)@WB; st=np.array([n**3,n**2,n,1]); G=G.astype(np.int32)      # matrix-free (memory: index arrays only)
    sh=[(np.eye(4,dtype=int)[b],e2/2) for b in range(4)]
    if U: sh+=[(np.array([[-1,1,0,0],[0,-1,1,0],[0,0,-1,1],[1,0,0,-1]])[:,x_],U) for x_ in range(4)]
    hops=[]
    for s,co in sh:
        Dg=Dg-co*c[0]/dl**2
        for m in (-4,-3,-2,-1,1,2,3,4):
            G2=G+m*s; k=np.floor_divide(G2,n); v2=Vv+k.sum(1); G2=G2-n*k; good=(v2>=0)&(v2<7); j=np.full(cnt,-1,dtype=np.int32); j[good]=lab[(G2[good]*st).sum(1),v2[good]]; hops.append((np.where(j<0,cnt,j).astype(np.int32),-co*c[abs(m)]/dl**2))
    def mv(y):
        y=np.append(y.ravel(),0.); z=Dg*y[:-1]
        for ix,co in hops: z+=co*y[ix]
        return z
    w,v=sla.eigsh(sla.LinearOperator((cnt,cnt),matvec=mv,dtype=float),k=3,which='SA',tol=1e-9,ncv=40,v0=np.exp(-x**2/4)*(1+rng.random(cnt))); return np.sort(w),cnt
for e2,U,J in ([(1.,0.,.5),(1.,.2,.5),(.8,.1,1.5)][CASE:CASE+1] if PART=='cells' else []):
    r=solve('ring',e2,U,J,cut=6,qmax=8.,ng=41,wb=WB); d=[]
    for n in (10,12,14): wu,cnt=unitary(e2,U,J,n); d.append(np.abs(wu-r['w']))
    rep(f'3a ring e2={e2} U={U} J={J}: theta=0 representation (A mod 2 pi dm) = charges + oscillator; E0,E1,E2, then differences at n=14, 12, 10 steps per 2 pi',d[2].max()<2e-3 and all(d[2]<d[1]) and all(d[1]<d[0]+1e-9),*r['w'],'n14',*d[2],'n12',*d[1],'n10',*d[0])
if PART=='cells' and CASE==1: rep('   control: Coulomb energy left out is seen',abs(solve('ring',1.,.2,.5,cut=5,qmax=8.,ng=41)['w'][0]-solve('ring',1.,.2+.125,.5,cut=5,qmax=8.,ng=41)['w'][0])>5e-3)
mb=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
# 3b  strong coupling side: wells A=2 pi k with dk != 0
if PART=='wells': print('3b ring, lambda=4: M/lam=e^3 sqrt J, gap/m, well energy 2 pi^2 lam/M, Theorem 1 ceiling/m')
tab=[]
for x in ([1,3,5,20,50,100,200][CASE:CASE+1] if PART=='wells' else []):
    lam=4.; M=lam*x; m=np.sqrt(M); e2=m/lam; J=m*lam
    cu,qm,ng,cu1,qm1,ng1=(10,2.4,27,9,2.2,25) if x<=5 else (8,6.,73,7,5.4,57); a=solve('ring',e2,0.,J,cut=cu,qmax=qm,ng=ng,nev=2); g=(a['w'][1]-a['w'][0])/m; tab.append((x,g)); ceil=np.sqrt(4+M)/m
    rep(f'   x={x}: ',g<=ceil+1e-9,g,2*np.pi**2/x,ceil)
if PART=='wells':
    b=solve('ring',m/lam,0.,m*lam,cut=cu1,qmax=qm1,ng=ng1,nev=2); rep('   converged (smaller basis)',abs((b['w'][1]-b['w'][0])/m-g)<1e-3,(b['w'][1]-b['w'][0])/m)
    if x<=5: rep('   gap >= m/4 for e^3 sqrt J <= 5',g>=.25)
    if x>=100: rep('   control: gap >= m/4 is false here (flux lines), so a condition on e^3 sqrt J is needed',g<.25)
# 3c small J: response, monotonicity, character of the low state
def chi(r):
    v=r['v'][:,0]; a=(v.reshape(r['shape'])*r['q'][None]).ravel(); E0=r['w'][0]
    op=sla.LinearOperator((r['n'],)*2,matvec=lambda x:r['mv'](x)-E0*x+v*np.vdot(v,x),dtype=complex); y,info=sla.cg(op,a,rtol=1e-9,maxiter=4000); y-=v*np.vdot(v,y)
    return 2*np.vdot(a,y).real,info,a,y
for nm,cut,ng in ([('ring',4,31)] if PART=='ring' else [('ladder',2,9)] if PART=='ladder' else []):
    for e2,U,J in [(1.,0.,.2),(1.,.3,.4),(3.,0.,.6),(.5,.1,.3)][CASE:CASE+1]:
        qm=4.6*np.sqrt(max(e2,.5)) if nm=='ring' else 2.7*np.sqrt(e2); r=solve(nm,e2,U,J,cut=cut,qmax=qm,ng=ng); c,info,a,y=chi(r); k2=r['k2']; gap=r['w'][1]-r['w'][0]; Pi=k2/e2-k2**2*c/e2**2
        h=.05; q0=lambda Ue,hh: solve(nm,1.,Ue,J,h=hh,cut=cut,gauge=False,nev=1)['w'][0]
        P=lambda Ue: 2*(q0(Ue,h)-q0(Ue,0.))/h**2
        up=P(U+e2/2/r['kmax']); wrong=P(U+e2/2/r['kmin']*2)
        v1=r['v'][:,1]; ov=abs(np.vdot(v1,a))**2/np.vdot(a,a).real; en=(np.vdot(y,r['mv'](y)).real/np.vdot(y,y).real-r['w'][0])
        rep(f'3c {nm} e2={e2} U={U} J={J}: gap^2<=e2/chi, 0<=Pi<=Pi_rot(U+e2/2/lmax), energy of (H-E0)^-1 a Psi0 <= (e2/chi)^1/2 | gap/kappa, bound, Pi, Pi_rot, state energy/kappa, overlap',info==0 and gap**2<=e2/c+1e-7 and -1e-7<=Pi<=up*(1+3e-3)+1e-7 and en<=np.sqrt(e2/c)+1e-7,gap/np.sqrt(k2),np.sqrt(e2/c/k2),Pi,up,en/np.sqrt(k2),ov,'control Pi_rot(U+e2/lmin):',wrong)
        if nm=='ring' and U==0.: rep('   control: too large U\' violates the comparison',wrong<Pi)
rep('peak memory below 300 MB:',mb()<300,mb())
print('RESULT exact_small',PART,CASE,'PASS' if bad==0 else f'BAD {bad}'); raise SystemExit(0 if bad==0 else 1)
