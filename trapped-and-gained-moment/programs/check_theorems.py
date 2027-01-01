# Numerical tests of the statements of the paper (floating point; numpy only). Every block has a control that must fail.
import numpy as np, itertools, resource, sys
rng=np.random.default_rng(20270101); ok=True
def need(c,s):
    global ok; ok&=bool(c); print(('ok   ' if c else 'BAD  ')+s)
# ---- Theorem 1: units with two states, exact master equation, temperature history, field left on against field taken away
n=5; S=np.array(list(itertools.product((-1,1),repeat=n)),float); idx={tuple(s):k for k,s in enumerate(S.astype(int))}
flip=np.array([[idx[tuple(int(v)*(-1 if j==i else 1) for j,v in enumerate(s))] for i in range(n)] for s in S])
def evolve(p,J,b,mu,barrier,T,h,steps):
    # one temperature step: flips with rate min(1,exp(-(barrier+s f)/T)), f = local field; uniformised chain
    f=mu*h+b+S@J.T; w=np.exp(-np.clip((barrier+S*f)/T,0,700))/n
    for _ in range(steps):
        out=p[:,None]*w; q=p-out.sum(1); np.add.at(q,flip,out); p=q
    return p
def histories(sign,mixed):
    J=np.triu(rng.exponential(size=(n,n)),1)*rng.uniform(0,4); J=sign*(J+J.T); b0=3*rng.normal(size=n); b1=2*rng.normal(size=n); A=rng.uniform(0,4,n); mu0=rng.uniform(.3,1.5,n); H=rng.uniform(.2,3)
    Ts=np.r_[np.linspace(4,.15,25),np.linspace(.15,4,25)]; worst=-9; p=np.ones(2**n)/2**n; q=None
    tc=rng.uniform(.6,2.5,n)
    for k,T in enumerate(Ts):
        mu=mu0*((T/tc-1) if mixed else 1/(1+T)); J1=J/(1+T); b=b0+b1*T; st=int(rng.integers(1,30))
        if k==25: q=p.copy()
        p=evolve(p,J1,b,mu,A,T,H,st)
        if q is not None: q=evolve(q,J1,b,mu,A,T,H*max(0,1-(k-24)/3),st); worst=max(worst,(q@S@mu)-(p@S@mu))
    return worst
a=max(histories(1,False) for _ in range(150)); need(a<1e-12,'Theorem 1: 150 random magnets, ferromagnetic bonds, heating and cooling: largest trapped minus in-field moment %.1e (<= 0)'%a)
a=max(histories(-1,False) for _ in range(150)); need(a>1e-3,'control, antiferromagnetic bonds: violation found, %.3f'%a)
a=max(histories(1,True) for _ in range(150)); need(a>1e-3,'control, moments that change sign with temperature (compensation point): violation found, %.3f'%a)
# the two examples printed on page one
def relax(s,h,m,J,b):
    while True:
        f=np.array(m)*h+np.array(b)+np.array([J*s[1],J*s[0]]); k=[i for i in (0,1) if s[i]*f[i]<0]
        if not k: return s
        i=max(k,key=lambda i:-s[i]*f[i]); s=list(s); s[i]*=-1
s=[1,-1]; tr=[]
for h in np.linspace(1,0,21): s=relax(s,h,(1,2),-2.5,(-3,0)); tr.append(s[0]+2*s[1])
need(tr[0]==-1 and tr[-1]==1,'example 1: two moments 1 and 2, antiferromagnetic bond 2.5, local field -3 on the small one, start (+,-) in field 1: moment %d -> %d while the field falls to 0'%(tr[0],tr[-1]))
def ferri(H,T,s,w=.02): m=(T-100)/100; return (1 if m>0 else -1) if abs(m)*H>w else s   # the unit turns only when |m| H exceeds w
s=1
for T in range(195,49,-1): s=ferri(.03,T,s)
s_on=s_off=s
for T in list(range(50,9,-1))+list(range(10,151)): s_on=ferri(.03,T,s_on); s_off=ferri(0,T,s_off)
need(s_off*.5==.5 and s_on*.5==-.5,'example 2: unit with moment (T-100)/100, compensation at T = 100, cooled in a constant field to 50, then with the field on or off to 10 and back: at T = 150 trapped %+.1f, field left on %+.1f'%(s_off*.5,s_on*.5))
# ---- demagnetising field: many equal units in a common internal field h - N M, constant temperature
def demag(hist,c,w,N,s):   # hist: list of (field, width factor); equal moments 1/n; one unit at a time, the one furthest beyond its threshold; a unit does not feel its own field
    out=[]; k=len(c)
    for h,q in hist:
        while True:
            x=h-N*(s.mean()-s/k); e=np.where(s<0,x-(c+w*q),(c-w*q)-x); i=int(np.argmax(e))
            if e[i]<=0: break
            s[i]*=-1
        out.append(s.mean())
    return np.array(out),s
rise=-9; warm=-9
for t in range(60):
    k=300; c=rng.normal(size=k)*rng.uniform(.1,1)+rng.normal()*.2; w=rng.exponential(size=k)*rng.uniform(.1,1)+.02; N=rng.uniform(.5,20); H=rng.uniform(.05,1)
    _,s0=demag([(H,q) for q in np.linspace(0.02,1,40)],c,w,N,np.where(c<H,1.,-1.))
    m,s1=demag([(h,1) for h in np.linspace(H,0,40)],c,w,N,s0.copy()); rise=max(rise,np.diff(m).max())
    q=np.linspace(1,.02,40); a,_=demag([(0,v) for v in q],c,w,N,s1.copy()); b,_=demag([(H,v) for v in q],c,w,N,s0.copy()); warm=max(warm,(a-b).max())
need(rise<=2.1/300,'demagnetising field, constant temperature, 60 flat magnets of 300 equal units: largest rise while the field falls %.4f (one unit: %.4f)'%(rise,2/300))
print('info demagnetising field, then warming with the field on or off (not covered by a theorem): largest trapped minus in-field moment found %.3f'%warm)
# ---- Theorem 2: closed quantum systems that start in equilibrium
def expmh(H,t): w,v=np.linalg.eigh(H); return (v*np.exp(-1j*t*w))@v.conj().T
P=[np.array([[0,1],[1,0]]),np.array([[0,-1j],[1j,0]]),np.diag([1,-1])]; N=4
op=lambda a,i:np.kron(np.kron(np.eye(2**i),P[a]),np.eye(2**(N-i-1)))
w1=w2=ctl=-9
for t in range(60):
    H0=sum(rng.normal()*op(a,i)@op(b,j) for i in range(N) for j in range(i) for a in range(3) for b in range(3))+sum(.5*rng.normal()*op(a,i) for i in range(N) for a in range(3)); m=sum(rng.uniform(.3,2)*op(2,i) for i in range(N)); h=np.linspace(rng.uniform(.5,4),0,40); T=rng.uniform(.1,3); dt=rng.uniform(.01,2)
    for sg in (1,-1):
        w,v=np.linalg.eigh(H0-m*h[0]); p=np.exp(-sg*(w-w.min() if sg>0 else w-w.max())/T); r=(v*(p/p.sum()))@v.conj().T; M=[np.trace(r@m).real]
        for k in range(1,40): U=expmh(H0-m*h[k],dt); r=U@r@U.conj().T; M.append(np.trace(r@m).real)
        M=np.array(M); x=h[0]-h; run=np.array([M[:k]@np.diff(x[:k+1])/x[k] for k in range(1,40)])
        if sg>0: w1=max(w1,(M[1:]-run).max()); w2=max(w2,(M-M[0])[1:].max())
        else: ctl=max(ctl,(M-M[0]).max())
need(w1<1e-9 and w2<1e-9,'Theorem 2: 60 random four-spin systems: M(h) minus mean %.1e, M(h) minus M(B0) %.1e (<= 0)'%(w1,w2)); need(ctl>.1,'control, start that is not equilibrium: violation %.2f'%ctl)
# ---- Theorem 3: body of revolution on a grid, arbitrary current limits
def body(R,Z,nr,nz,box=4):   # five-point scheme for u = r A in a wide can (u of the currents = 0 on its wall); returns u in the cells of the body per unit cell current, and r^2/2
    dr,dz=R/nr,Z/nz; mr=box*nr; h=dz; mz=nz+2*int(np.ceil(1.5*box*R/2/h/2))
    while mr*mz>2200: mr-=1; mz-=2 if mz>nz+4 else 0
    c=lambda i,k:i*mz+k; A=np.zeros((mr*mz,)*2); r=(np.arange(mr)+.5)*dr
    for i in range(mr):
        for k in range(mz):
            e=c(i,k); A[e,e]+=2/r[i]**2*dz if i==0 else 0
            for (p,q,w) in ((i+1,k,dz/dr/(r[i]+dr/2)),(i-1,k,dz/dr/(r[i]-dr/2) if i else 0),(i,k+1,dr/dz/r[i]),(i,k-1,dr/dz/r[i])):
                if not w: continue
                A[e,e]+=w
                if 0<=p<mr and 0<=q<mz: A[e,c(p,q)]-=w
    k0=(mz-nz)//2; cells=[c(i,k) for i in range(nr) for k in range(k0,k0+nz)]; B=np.zeros((mr*mz,len(cells))); B[cells,range(len(cells))]=1
    G=np.linalg.solve(A,B)[cells]; rr=np.repeat(r[:nr],nz); return (G+G.T)/2,rr*rr/2
def solve(L,g,lo,hi,x):   # minimise x L x/2 - g x in the box: coordinate descent, then exact solve on the free set
    d=np.diag(L); y=L@x-g
    for it in range(4000):
        big=0
        for i in range(len(x)):
            v=min(hi[i],max(lo[i],x[i]-y[i]/d[i])); q=v-x[i]
            if q: y+=L[:,i]*q; x[i]=v; big=max(big,abs(q))
        if it%10==9 or big<1e-13:
            f=(x>lo+1e-11)&(x<hi-1e-11); z=x.copy(); z[f]=np.linalg.solve(L[np.ix_(f,f)],(g-L[:,~f]@x[~f])[f]) if f.any() else 0
            e=L@z-g
            if (z>=lo-1e-10).all() and (z<=hi+1e-10).all() and (e[z<=lo+1e-11]>-1e-9).all() and (e[z>=hi-1e-11]<1e-9).all(): return np.clip(z,lo,hi)
    raise SystemExit('no convergence')
def run(L,a,I,path,h0=0.):
    x=np.zeros(len(a)); h=h0; out=[]; cur=[]
    for g in path: x=solve(L,L@x-a*(g-h),-I,I,x.copy()); h=g; out.append(a@x); cur.append(x.copy())
    return np.array(out),np.array(cur)
def twin(V,H,d,kind,nu=2000):   # switching units, half widths d_j, centres uniform in |c|<d_j, weights from the second differences of V
    r=-np.diff(np.diff(np.r_[0,V,V[-1]])/d[0]); M=0
    for w,q in zip(d,r):
        c=((np.arange(nu)+.5)/nu*2-1)*w; s=np.where(c<(H if kind=='FC' else 0),1,-1)
        if kind=='ZFC': s=np.where(H>=c+w,1,np.where(H<=c-w,-1,s))
        s=np.where(0>=c+w,1,np.where(0<=c-w,-1,s)); M+=q*w*s.mean()
    return M
for name,R,Z,nr,nz,rand in (('disc 10:1, uniform limit',1,.1,12,2,0),('cylinder 1:1, uniform limit',1,1,8,5,0),('thick ring stack, random limits with holes',1,.6,9,5,1)):
    L,a=body(R,Z,nr,nz); I=np.ones(len(a)); 
    if rand: I=rng.uniform(0,1,len(a))*(rng.random(len(a))>.2)+1e-6
    m=20; top=1e-3
    while run(L,a,I,[-top])[0][0]<.97*(a@I): top*=1.3
    d=top/m*np.arange(1,m+1); V,C=run(L,a,I,-d); mono=np.diff(C,axis=0).min(); conc=np.diff(np.diff(np.r_[0,V])).max()/V[-1]; one=max(abs(a@solve(L,a*h,-I,I,np.zeros(len(a)))-v) for h,v in zip(d,V))/V[-1]
    dev=tw=0; rows=[]
    for k in (4,8,12,16,20):
        z=run(L,a,I,np.r_[d[:k],d[:k][::-1][1:],0.])[0][-1]; r=2*V[k//2-1]-V[k-1]; dev=max(dev,abs(z-r)/V[-1]); tf,tz=twin(V,d[k-1],d,'FC'),twin(V,d[k-1],d,'ZFC'); tw=max(tw,abs(tf-V[k-1])/V[-1],abs(tz-z)/V[-1]); rows.append('%.3f: %.4f %.4f %.4f %.4f'%(d[k-1]/d[-1],V[k-1]/V[-1],z/V[-1],tf/V[-1],tz/V[-1]))
    need(mono>-1e-9 and conc<1e-7 and one<1e-7 and dev<1e-7 and tw<2e-3,'Theorem 3, %s: currents only grow (%.0e), FC concave (%.0e), one step = many steps (%.0e), ZFC(H)-2FC(H/2)+FC(H) = %.0e, magnet twin within %.0e of saturation'%(name,mono,conc,one,dev,tw))
    print('     H/Hmax: FC, ZFC of the critical state; FC, ZFC of the magnet [share of the largest FC value]  '+' | '.join(rows))
# ---- three large units in a common demagnetising field h - M: the inequality fails
s3=np.array([1,-1,1]); m3=np.array([1.,2.,3.]); up=np.array([1.6,-.5,-99.]); dn=np.array([-1.6,-10.5,-99.5]); M3=[]
for hh in (.8,0.):
    for _ in range(9): xx=hh-m3@s3; s3=np.where(xx>=up,1,np.where(xx<=dn,-1,s3))
    M3.append(m3@s3)
need(M3==[2.,4.],'example 3: three large units (moments 1, 2, 3) in the common field h - M: at rest with moment %g in the field .8, moment %g after its removal: not many small units'%tuple(M3))
# ---- Lemma 4: unknown linear background
bad=0; h=np.linspace(6,0,241)
for t in range(500):
    c=rng.normal(size=200)*rng.uniform(.1,3); w=rng.exponential(size=200)*rng.uniform(.1,3); mu=rng.exponential(size=200); s=rng.choice([-1,1],200); M=[]
    for x in h: s=np.where(x>=c+w,1,np.where(x<=c-w,-1,s)); M.append(mu@s)
    M=np.array(M)+50*rng.normal()*h; k=10; bad+=(M[k]-M[0])*(6-.25)/.25-(M[-1]-M[k])>2*mu.sum()+1e-9
need(bad==0,'Lemma 4: %d of 500 random magnets with random linear background violate the bound'%bad)
print('ALL OK' if ok else 'SOMETHING FAILED'); print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3))); sys.exit(0 if ok else 1)
