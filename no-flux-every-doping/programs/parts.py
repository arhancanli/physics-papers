# Tests of steps of Lemma 13, Theorems 6, 7(b), 8 and Proposition 9. Written from the statements of the paper, separately from electrons.py and maps.py.
# Floating point, small systems, no part of a proof. Lines with 'control' test that a wrong variant fails.
import itertools, math, resource, sys, time
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
rng=np.random.default_rng(77); bad=0; t0=time.time()
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
def say(ok,txt):
    global bad
    if not ok: bad+=1
    print(('ok    ' if ok else 'FAILED'),txt,flush=True)
    if peak()>280: print('memory limit'); sys.exit(3)
def low(M): return sla.eigsh(M,k=1,which='SA',ncv=40,tol=1e-10,return_eigenvectors=False)[0]
# ---------- 1. electrons, N=2, triangle 0->1->2->0, every spin state, true fermion signs
ns=3; bonds=[(0,1),(1,2),(2,0)]
orb={('a',v):v for v in range(3)}
for i,(v,w) in enumerate(bonds): orb[(i,'t')]=3+2*i; orb[(i,'h')]=4+2*i
cell={v:[orb[('a',v)]]+[orb[(i,'t')] for i,b in enumerate(bonds) if b[0]==v]+[orb[(i,'h')] for i,b in enumerate(bonds) if b[1]==v] for v in range(3)}
NO=9; Ne=4; Nh=6-Ne
st=[s for s in itertools.combinations(range(2*NO),Ne)]; st=[sum(1<<m for m in s) for s in st]; idx={s:i for i,s in enumerate(st)}; D=len(st)
def op(s,cre,m):
    if bool(s>>m&1)==cre: return None
    return s^(1<<m),(-1)**bin(s&((1<<m)-1)).count('1')
def sing(A): # list of (coeff, creation modes left to right)
    if not A: return [(1.,[])]
    i,j=A; return [(2**-.5,[2*i,2*j+1]),(-2**-.5,[2*i+1,2*j])]
def E(vec,v,Ap,A): # s_A' Pi_v s_A^* on dict
    out={}
    for s,c in vec.items():
        if any((s>>(2*o)&1)+(s>>(2*o+1)&1)!=(o in A) for o in cell[v]): continue
        for ca,ms in sing(A):
            r=(s,c*ca)
            for m in ms:
                q=op(r[0],False,m)
                if q is None: r=None;break
                r=(q[0],r[1]*q[1])
            if r is None: continue
            for cb,mp in sing(Ap):
                u=(r[0],r[1]*cb)
                for m in reversed(mp): q=op(u[0],True,m); u=(q[0],u[1]*q[1])
                out[u[0]]=out.get(u[0],0)+u[1]
    return out
def mat(f):
    R,C,X=[],[],[]
    for j,s in enumerate(st):
        for s2,c in f({s:1.}).items(): R.append(idx[s2]);C.append(j);X.append(c)
    return sp.csr_matrix((X,(R,C)),shape=(D,D),dtype=complex)
def add(*ds):
    o={}
    for d in ds:
        for k,c in d.items(): o[k]=o.get(k,0)+c
    return o
sets=lambda v:[()]+[tuple(x) for x in itertools.combinations(sorted(cell[v]),2)]
P=[mat(lambda x,v=v:add(*[E(x,v,A,A) for A in sets(v)])) for v in range(3)]
occ=np.array([[(s>>(2*o)&1)+(s>>(2*o+1)&1) for o in range(NO)] for s in st])
Q=sum(sp.diags((occ[:,3+2*i]+occ[:,4+2*i]-1.)**2) for i in range(3))
Tf,Tb=[],[]  # bond electron tail->head, head->tail
for i,(v,w) in enumerate(bonds):
    av,aw,t,h=orb[('a',v)],orb[('a',w)],orb[(i,'t')],orb[(i,'h')]
    def move(x,nu):
        o={}
        for A in sets(v):
            for B in sets(w):
                if av in A or aw not in B or (t in A)!=(nu==0) or (h in B)!=(nu==1): continue
                Ap=tuple(sorted(set(A)^{av,t})); Bp=tuple(sorted(set(B)^{aw,h}))
                o=add(o,E(E(x,w,Bp,B),v,Ap,A))
        return o
    Tf.append(mat(lambda x:move(x,0))); Tb.append(mat(lambda x:move(x,1)))
I=sp.identity(D,format='csr'); J=7.;U=6.
def Hel(th,chi=(0,0,0),J=J):
    H=J*sum(I-p for p in P)+U*Q
    for i in range(3):
        T=np.exp(1j*th[i])*(np.exp(1j*chi[i])*Tf[i]+np.exp(-1j*chi[i])*Tb[i]); H=H-T-T.conj().T
    return H.tocsr()
def Eb(th,n,u=(1,1,1)): # bosons on the triangle
    c=[frozenset(x) for x in itertools.combinations(range(3),n)]; M=np.zeros((len(c),)*2,complex)
    for j,s in enumerate(c):
        for i,(v,w) in enumerate(bonds):
            if v in s and w not in s: k=c.index(s-{v}|{w}); M[k,j]-=u[i]*np.exp(1j*th[i]); M[j,k]-=u[i]*np.exp(-1j*th[i])
    return np.linalg.eigvalsh(M)[0]
Emu=lambda th,mu:min(Eb(th,n)-mu*n for n in range(4))
d1=d2=0; viol=0; m6=9; c6=9
for r in range(6):
    b=[.3,1.,math.pi/2,2.2,2.9,-1.3][r]; al=rng.normal(size=3); th=np.array([al[0]-al[1],al[1]-al[2],al[2]-al[0]+b]); chi=rng.uniform(-3,3,3)
    e0=low(Hel(th)); d1=max(d1,abs(e0-low(Hel(th,chi)))); d2=max(d2,abs(e0-min(Eb(th,Nh,(1,1,s)) for s in(1,-1))))
    for mu in (0.,1.,2.):
        g=Emu(2*th,mu)-Emu(0*th,mu); m6=min(m6,e0-Eb(0*th,Nh)-g/4); c6=min(c6,e0-Eb(0*th,Nh)-g)
say(d1<1e-7 and d2<1e-7,f'1a triangle, {D} electron states, 6 fields: random phases of the bond electrons move the lowest level by {d1:.0e}; it is the boson level in the best Z_2 field up to {d2:.0e}')
say(m6>-1e-8 and c6<-.1,f'1b Lemma 13 (every state of the electrons): smallest margin {m6:.4f}; control, factor 1 in the place of 1/N^2: {c6:.3f} < 0')
# Proposition 9 (i): W=sum h_i s_i with random vectors, as an operator inequality
def spin(o,a):
    R,C,X=[],[],[]
    for j,s in enumerate(st):
        up,dn=s>>(2*o)&1,s>>(2*o+1)&1
        if up+dn!=1: continue
        if a==2: R.append(j);C.append(j);X.append(.5 if up else -.5)
        else:
            s2=s^(3<<(2*o)); R.append(idx[s2]);C.append(j);X.append(.5 if a==0 else (.5j if up else -.5j))
    return sp.csr_matrix((X,(R,C)),shape=(D,D),dtype=complex)
S=[[spin(o,a) for a in range(3)] for o in range(NO)]
rat=[];mn=9;ctl=9;first=[]
for r in range(4):
    h=rng.normal(size=(NO,3)); h/=np.linalg.norm(h,axis=1)[:,None]; zp=4.76
    Wv=[sum(zp*h[o,a]*S[o][a] for o in cell[v] for a in range(3)).tocsr() for v in range(3)]; W=sum(Wv)
    z=max(-low(-(w+0*I)) for w in Wv); om=3*(z+2*z*z)   # one face, it counts for three sites
    Def=sum(I-p for p in P)
    for b in (.02,.1):
        mn=min(mn,low(b*W+Def+om*b*b*I)); ctl=min(ctl,low(b*W+om*b*b/400*I))
    th0=np.zeros(3); e=[low(Hel(th0)+b*W)-low(Hel(th0)) for b in (.01,.02)]; rat.append(e[1]/e[0])
    if r==0: say(max(abs((p@w@p)).max() for p,w in zip(P,Wv))<1e-12,'1c P_v W_v P_v = 0 for the spins in a field; norm z = %.2f, omega = %.0f'%(z,om))
say(mn>=-1e-8 and ctl<0,f'1d operator inequality W >= -sum(1-P_v) - omega b^2: smallest eigenvalue of the difference {mn:.4f}; control without the term 1-P_v and omega/400: {ctl:.3f} < 0')
say(all(3.8<x<4.2 for x in rat),'1e energy of the spins for doubled field, ratio '+' '.join('%.3f'%x for x in rat))
S3=sum(S[o][2] for o in (0,1,2)); nA=sp.diags(occ[:,0]-0.).tocsr()
e=[low(Hel(np.zeros(3))+b*nA)-low(Hel(np.zeros(3))) for b in (.01,.02)]; say(e[1]/e[0]<2.2,f'1f [control] a site energy of first order: ratio {e[1]/e[0]:.3f}, not 4')
# ---------- 2. Proposition 9 (ii): exchanges inside a singlet of four electrons
perms=list(itertools.permutations(range(4)))
def pm(p):
    M=np.zeros((16,16))
    for s in range(16):
        b=[(s>>k)&1 for k in range(4)]; M[sum(b[k]<<p[k] for k in range(4)),s]=1
    return M
Pi=[pm(p) for p in perms]; inv=[perms.index(tuple(np.argsort(p))) for p in perms]
def vb(a,b,c,d):
    v=np.zeros(16)
    for x,y in itertools.product((0,1),repeat=2): v[(x<<a)+((1-x)<<b)+(y<<c)+((1-y)<<d)]=(-1)**(x+y)/2
    return v
s1=vb(0,1,2,3); s2=vb(0,2,1,3); s2=s2-s1*(s1@s2); s2/=np.linalg.norm(s2)
def test(s,sp_=None,sym=False):
    sp_=s if sp_ is None else sp_
    R=np.outer(sp_,s.conj()); A=np.array([p.ravel() for p in Pi]).T; c=np.linalg.lstsq(A.astype(complex),R.ravel().astype(complex),rcond=None)[0]; res=np.abs(A@c-R.ravel()).max()
    u_,sv,vt=np.linalg.svd(A); null=vt[14:]; x=null.T@rng.normal(size=10)          # the 24 permutations are dependent (rank 14): add a null vector
    if np.iscomplexobj(s): x=x+1j*(null.T@rng.normal(size=10))
    c=c+x; c=(c+np.conj(c[inv]))/2 if sp_ is s else c; res=max(res,np.abs(A@c-R.ravel()).max(),14-(sv>1e-9).sum())
    f=rng.uniform(-1,1,24); f=(f-f[inv])/2 if sp_ is s else f
    out=[]
    for eps in (1e-3,2e-3):
        W=sum(ci*(np.exp(1j*eps*fi)-1)*p for ci,fi,p in zip(c,f,Pi)); out.append((sp_.conj()@W@s,np.linalg.norm(W,2),np.abs(W-W.conj().T).max()))
    return c,res,out
s=.6*s1+.8*s2; c,res,o=test(s)
say(res<1e-12 and abs(c.imag).max()<1e-12 and o[0][2]<1e-15 and abs(o[1][0]/o[0][0]-4)<.01 and abs(o[1][1]/o[0][1]-2)<.01,f'2a real singlet of 4 spins: real coefficients, W hermitian, norm of first order ({o[1][1]/o[0][1]:.3f}), mean of second order ({(o[1][0]/o[0][0]).real:.3f})')
c,res,o=test((s1+1j*s2)/2**.5); say(abs(o[1][0]/o[0][0]-2)<.05,f'2b [control] complex singlet (handed): mean of first order, ratio {(o[1][0]/o[0][0]).real:.3f}')
c,res,o=test(s,s2); say(res<1e-12 and abs(o[0][0].real)<1e-2*abs(o[0][0].imag),f'2c element between two different real singlets: first order is a phase (real/imaginary part {abs(o[0][0].real/o[0][0].imag):.1e})')
# ---------- 3. Theorem 7(b), N=2,4,6: the operator D_x on patterns of bonds of the torus, side 5
LL=5; nb=lambda v:[(tuple((v[k]+(k==j)*s)%LL for k in range(3)),j,s) for j in range(3) for s in(1,-1)]
def solve(x,N): # spanning tree, z with +1 (mod N) for the bond electrons of each cell of x; None if impossible
    x=list(x); par={x[0]:None}; order=[x[0]]
    for v in order:
        for w,j,s in nb(v):
            if w in x and w not in par: par[w]=(v,j,s); order.append(w)
    if len(order)<len(x): return None
    need={v:1 for v in x}; z={}
    for w in reversed(order[1:]):
        v,j,s=par[w]; bond=(v,j) if s==1 else (w,j); head=(s==1) # w is the head if s=1
        q=need[w]%N; z[bond]=q if head else -q%N; need[v]+=q   # head gains z, tail loses z
    return z if need[x[0]]%N==0 else None
def count(v,nu,N): # electrons on bond ends at v: head end nu, tail end N-1-nu
    return sum((N-1-nu[(v,j)]) if s==1 else nu[(w,j)] for w,j,s in nb(v))
ok=True; no=0
for N in (2,4,6):
    for r in range(60):
        x=[tuple(rng.integers(0,LL,3))]
        while len(x)<N:
            w=nb(x[rng.integers(len(x))])[rng.integers(6)][0]
            if w not in x: x.append(w)
        nu={(v,j):int(rng.integers(N)) for v in itertools.product(range(LL),repeat=3) for j in range(3)}; z=solve(x,N); nu2=dict(nu)
        for b_,q in z.items(): nu2[b_]=(nu2[b_]+q)%N
        near=set(x)|{w for v in x for w,_,_ in nb(v)}
        ok&=len(z)==N-1 and all((count(v,nu2,N)-count(v,nu,N)-(v in x))%N==0 for v in near)
        if N>2: no+=solve(x[:N-1],N) is None
say(ok and no==120,f'3a N=2,4,6: one electron less on each site of x is made good by the N-1 bonds of a tree, all cells stay 0 mod N (180 sets); [control] N-1 sites: impossible in {no} of 120')
# moving of the sites, 4x3 torus, 6 bosons, N=4
sg=[(a,b) for a in range(4) for b in range(3)]; bd={frozenset((sg.index((a,b)),sg.index(((a+1)%4,b)))) for a,b in sg}|{frozenset((sg.index((a,b)),sg.index((a,(b+1)%3)))) for a,b in sg}; bd=[tuple(x) for x in bd]
cf=[sum(1<<k for k in x) for x in itertools.combinations(range(12),6)]; ci={c:i for i,c in enumerate(cf)}
M=np.zeros((924,924))
for i,c in enumerate(cf):
    for a,b in bd:
        if (c>>a&1)!=(c>>b&1): M[ci[c^(1<<a)^(1<<b)],i]-=1
psi=np.abs(np.linalg.eigh(M)[1][:,0]); p=dict(zip(cf,psi**2)); del M
def G(x,y):
    fx,fy=sum(1<<k for k in x),sum(1<<k for k in y); return sum(math.sqrt(q*p[c^fx^fy]) for c,q in p.items() if c&fx==fx and c&fy==0)
a_=5*3**.5; w1=9; w2=-9; sw=lambda c,a,b:c if (c>>a&1)==(c>>b&1) else c^(1<<a)^(1<<b)
for r in range(200):
    q=rng.permutation(12); x,y=q[:4],q[4:8]; a,b=bd[rng.integers(len(bd))]; t=lambda k:b if k==a else a if k==b else k
    g0=G(x,y); g1=G([t(k) for k in x],[t(k) for k in y]); w1=min(w1,(a_**(4/3)*g0**.25)**.5-g1)
    A=rng.choice(cf,size=rng.integers(1,8),replace=False); A=[int(c) for c in A]; w1=min(w1,a_*sum(p[c] for c in A)**.25-sum(p[sw(c,a,b)] for c in A)); w2=max(w2,sum(p[sw(c,a,b)] for c in A)/sum(p[c] for c in A))
say(w1>0 and w2>1,f'3b moving of sites and exchange inequality, N=4, 200 trials: smallest margin {w1:.2f}; [control] p(TA) <= p(A) is false, largest ratio {w2:.1f}')
# ---------- 4. Theorem 8: 4x4 torus, jump u on the bonds from layer 4 to layer 1, all numbers of bosons
n=16; ix=lambda a,b:(a%4)*4+b%4; B=[(ix(a,b),ix(a+1,b),a==3,1) for a in range(4) for b in range(4)]+[(ix(a,b),ix(a,b+1),False,2) for a in range(4) for b in range(4)]
al=np.arange(1<<n); bit=[(al>>k)&1 for k in range(n)]
hop=[(al[(bit[v]==1)&(bit[w]==0)].astype(np.int32),(1<<v)^(1<<w),jmp) for v,w,jmp,_ in B]
one=[al[bit[k]==1].astype(np.int32) for k in range(n)]
def ap(z,g,x): # H_b(z) x - sum_k (conj(g_k) b_k + h.c.) x, matrix free
    x=x.ravel(); y=np.zeros(1<<n,complex)
    for s,m,jmp in hop: c=z if jmp else 1; y[s^m]-=c*x[s]; y[s]-=np.conj(c)*x[s^m]
    if g is not None:
        for k in range(n): s=one[k]; y[s^(1<<k)]-=np.conj(g[k])*x[s]; y[s]-=g[k]*x[s^(1<<k)]
    return y
def ground(z,g=None,vec=False,tol=1e-8):
    O=sla.LinearOperator((1<<n,)*2,matvec=lambda x:ap(z,g,x),dtype=complex)
    return sla.eigsh(O,k=1,which='SA',tol=tol,ncv=24,return_eigenvectors=vec)
e_,psi0=ground(1,vec=True,tol=1e-11); E0=e_[0]; psi0=psi0[:,0]; psi0=np.abs(psi0)
half_=np.linalg.norm(psi0[sum(bit)==8]); assert abs(half_-1)<1e-7  # half filling
def gd(z,f,fac=1.):
    g=np.zeros(n,complex); q=0.   # g=D_u f
    for v,w,jmp,_ in B:
        u=z if jmp else 1; d=f[w]-u*f[v]; g[w]+=d; g[v]-=np.conj(u)*d; q+=abs(d)**2
    return ground(z,g)[0]+fac*q-E0
mg=9; cg=9
for zeta in (-1,1j):
    for r in range(3):
        f=(rng.normal(size=n)+1j*rng.normal(size=n))*(.15,.4,1.)[r]; mg=min(mg,gd(np.conj(zeta),f)); cg=min(cg,gd(np.conj(zeta),f,.1))
say(mg>-1e-6 and cg<0,f'4a Gaussian domination with the jump, zeta=-1 and i: smallest margin {mg:.4f}; [control] a tenth of the square: {cg:.3f} < 0')
dv=0; cv=9; bnd=9
for nn,N in ((1,2),(1,4),(3,4),(-1,4)):
    k=nn/N; sg_=2*math.pi*k/4; zeta=np.exp(2j*math.pi*k); ph=np.ones(1<<n,complex)
    for a in range(4):
        for b in range(4): ph=ph*np.exp(1j*sg_*(a+1)*bit[ix(a,b)])
    v=ph*psi0; e=(v.conj()@ap(np.conj(zeta),None,v)).real-E0; ew=(v.conj()@ap(zeta,None,v)).real-E0
    S1=sum(2*(psi0[h[0]^h[1]]@psi0[h[0]]) for h,bb in zip(hop,B) if bb[3]==1)
    # hopping term enters once with its conjugate: <h_b>=2 Re<b_w^* b_v>
    dv=max(dv,abs(e-(1-math.cos(sg_))*S1)); bnd=min(bnd,2*math.sin(math.pi*k/4)**2*2*16/(4*math.sin(math.pi/4))-e)
    if nn%2 and N==4: cv=min(cv,abs(ew-e))
say(dv<1e-7 and bnd>0 and cv>.05,f'4b energy of the twisted state for k=1/2, 1/4, 3/4, -1/4: formula exact to {dv:.0e}, below the bound by {bnd:.3f}; [control] jump with the wrong sign: differs by {cv:.3f}')
wr=0; wc=0
for r in range(300):
    N=int(rng.choice([2,4,6])); nn=int(rng.integers(-7,8)); k=nn/N; z=np.exp(2j*np.pi*k*(np.arange(40)+.5)/40)*(1+.2*rng.normal(size=40))*np.exp(.25j*rng.normal(size=40)); ze=np.exp(2j*np.pi*nn/N)
    w=np.angle(np.r_[z[1:],ze*z[0]]/z).sum()/2/np.pi; wr=max(wr,abs(w-k)); w0=np.angle(np.roll(z,-1)/z).sum()/2/np.pi; wc+=abs(w0-k)>1e-6
say(wr<1e-9 and wc>100,f'4c covariant winding number of noisy polygons is n/N (error {wr:.0e}); [control] without zeta it is wrong in {wc} of 300')
# numbers of the winding paper for L=1000, length exp(50), with the formulas of its section 8
L=1000.;lm,lp=.399*L,.5*L;c1=.2828;m=.215;d=3;a1,b1,rho,r0=.13265,.11167,.32927,.0025896;a2,b2,k1,k2=.62368,.6427,.012189,.013607;A=L*L
de=2*rho-4*r0;s1_=m-a1-(c1+37*d*k1**2*L/lm)/(math.sin(math.pi/L)**2*lm*L);eta=b1-rho**2-2/(lm*A);vp=1+1/(lm-1)**2;t2=de*math.cos(math.pi/32)-b2
s2_=1-(8*lp/(3*L)*c1*vp+64/3*1.001*d*k2**2*vp+math.sqrt(64*d*vp/3)/A)/a2**2
lse=lambda *x:max(x)+math.log(sum(math.exp(y-max(x)) for y in x))
p1=lse(math.log(a1/s1_)-2*k1*(a1-b1)*A,math.log(lp*A+1)-eta**2*lm*A/8); p2=math.log(32)+lse(math.log(2/s2_)-2*k2*(b2-a2)*A,math.log(2)+2*math.log(lp*A+1)-t2**2*lm*A/4)
nn_=lm*A; ld=4*math.log(nn_+1)-r0**2*nn_/8+r0
lr=math.log(d)+50+2*math.log(L)+lse(math.log(2)+ld,.5*(math.log(2)+lse(math.log(4)+p1,math.log(3)+p2)))
say(min(s1_,s2_,eta,t2)>0 and lr<-100,f'4d winding paper, L=1000, length e^50: conditions {s1_:.4f} {s2_:.4f} {eta:.5f} {t2:.5f} > 0, ln r_* = {lr:.1f} (needed: <= -100)')
Tk=4*math.pi/1e2; say(2.25*Tk<=.28275<.2828 and 1.50001/.332<4.52 and 1/.332<4,f'4e constants: 9/4 T_k <= {2.25*Tk:.6f} L, 1.50001/0.332 = {1.50001/.332:.4f} <= 5, 1/0.332 = {1/.332:.3f} <= 4')
# ---------- 5. Theorem 6: field in space; one direction, field depends on x,y; a=1, torus of side 6, 20 points for each cell
Ls,q=6,20; n2=Ls*q; h=1/q; x=(np.arange(n2)+.5)*h; worst=9; 
def flux(Bf,avg):
    F=np.fft.fft2(Bf); box=np.zeros(n2); box[:q]=1; fb=np.fft.fft(box); K=np.outer(fb,fb); big=np.fft.ifft2(F*K).real*h*h      # flux through the cell that ends at a point
    if avg: big=np.fft.ifft2(np.fft.fft2(big)*K).real/q**2
    return big[q-1::q,q-1::q]
for r in range(20):
    Bf=rng.normal(size=(n2,n2))+rng.normal(); Bf=np.fft.ifft2(np.fft.fft2(Bf)*np.exp(-rng.uniform(0,.1)*np.add.outer(np.arange(n2),np.arange(n2)))).real; worst=min(worst,(Bf**2).sum()*h*h-(flux(Bf,True)**2).sum())
# all averaged face fluxes zero, field not zero: harmonics m and m+L
mm=1; s=lambda k:math.sin(math.pi*k/Ls)/(math.pi*k/Ls); xx=np.linspace(0,Ls,2401); phase=lambda k,x:np.cos(2*np.pi*k*x/Ls)
cc=-s(mm)**2/s(mm+Ls)**2; face=max(abs(s(mm)**2*phase(mm,i)+cc*s(mm+Ls)**2*phase(mm+Ls,i)) for i in range(Ls)); Bbar=lambda x:s(mm)*phase(mm,x)+cc*s(mm+Ls)*phase(mm+Ls,x)
half=max(abs(np.mean(Bbar(i+np.linspace(0,.5,4001)))*.5) for i in range(Ls))
say(worst>0,f'5a sum of (averaged face flux)^2 <= a * integral of B^2: smallest margin {worst:.3g}')
say(face<1e-12 and half>.05,f'5b a field with all averaged face fluxes b_p = {face:.0e} whose flux through half faces is {half:.2f}; so rule (R), |eta| <= kappa max|b_p|, cannot be used for bent paths in space; Theorem 6 has its own condition for them')
# ---------- 6. units
mu0,ec,hb_,me=1.25663706e-6,1.602176634e-19,1.054571817e-34,9.1093837e-31; t=.1*ec; aa=4e-10; g2=mu0*ec**2*aa*t/hb_**2; un=hb_/(ec*aa**2)
print(f'      6 g^2 = {g2:.4e}; unit {un:.1f} T; N=2: {.0690*g2/2*un*1e3:.3f} mT = {.0345*mu0*ec*t/(hb_*aa)*1e3:.3f} mT; part (b) {9.05e-11*g2/2*un:.2e} T; sizes {math.sqrt(math.pi/(.0345*g2))*aa*1e6:.3f} um, {math.sqrt(math.pi/(9.05e-11*g2/2))*aa*100:.2f} cm')
zs=hb_**2/(me*aa**2)/t; z=7*zs/2*3**.5; om=4*(z+2*z*z); print(f'      6 spins with the free moment, N=2: |h_i| <= {zs:.2f} t |b|, z = {z:.1f}, n_1=1, n_2=4, omega = {om:.0f}, 1/(4 omega) = {1/(4*om):.2e} (g^2 = {g2:.2e})')
print('ALL PASSED' if not bad else f'{bad} FAILED',f'peak {peak():.0f} MB, {time.time()-t0:.0f} s'); sys.exit(bad>0)
