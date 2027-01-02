# FLOATING POINT tests of the other steps.  Every line says what must hold and which control must fail.
import numpy as np, sys, resource, itertools
from numpy.linalg import eigh
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
# ---------- A. scale of Theorem 3 on a ring of 6 sites (a torus with one pair of mirrors, exact there), U from 8 to 800
n=6; B=[[s for s in range(2**n) if bin(s).count('1')==k] for k in range(n+1)]; I=[{s:i for i,s in enumerate(b)} for b in B]
def cm(x,k):
    m=np.zeros((len(B[k-1]),len(B[k])))
    for j,s in enumerate(B[k]):
        if s>>x&1: m[I[k-1][s^(1<<x)],j]=(-1)**bin(s&((1<<x)-1)).count('1')
    return m
def ham(a,b,U):
    h=[]
    for k in (a,b):
        m=np.zeros((len(B[k]),)*2)
        for i in range(n): z=cm(i,k).T@cm((i+1)%n,k); m-=z+z.T
        h.append(m)
    oa=np.array([[s>>i&1 for i in range(n)] for s in B[a]])-.5; ob=np.array([[s>>i&1 for i in range(n)] for s in B[b]])-.5
    return np.kron(h[0],np.eye(len(B[b])))+np.kron(np.eye(len(B[a])),h[1])+np.diag((U*(oa@ob.T)).ravel())
d=len(B[3]); eps=[1,-1]*3
Sz=[np.diag(np.array([[((s>>i&1)-(r>>i&1))/2*eps[i] for r in B[3]] for s in B[3]]).ravel()) for i in range(n)]     # staggered S^3
gx,gw=np.polynomial.legendre.leggauss(8); gx=(gx+1)/2; gw=gw/2
def wop(z,U,E,V,psi,creat_first):
    # vector of w_z applied to psi;  w_z = s^-2 int int Tord[c+_u(r) c_u(r') - (d)]  (even site) or Tord[c_u(r) c+_u(r') - (d)] (odd site), letters e^{rH} O e^{-rH}, |r| <= s/2
    s=1/abs(U); out=0
    for sp,sg in ((0,1),(1,-1)):
        up=lambda k: np.kron(cm(z,k),np.eye(d)) if sp==0 else -np.kron(np.eye(d),cm(z,k))   # (-1)^3 for the second species
        dn=up(3); cr=up(4).T                                                                  # c: 3->2,  c+: 3->4
        for first,C in ((1,cr),(0,dn)):                                                       # operator that acts first
            kk=4 if first else 2; hh=ham(kk,3,U) if sp==0 else ham(3,kk,U); e2,v2=eigh(hh); M=v2.T@C@V; p=V.T@psi
            late_is_creation=not first; sign=1 if (late_is_creation==creat_first) else -1
            for x,wx in zip(gx,gw):
                for y,wy in zip(gx,gw):
                    r1=s*(x-.5); r0=-s/2+(r1+s/2)*y; wt=wx*wy*(r1+s/2)/s                      # r1 later, r0 earlier; area element / s^2
                    t=M@(np.exp(-r0*E)*p); t=np.exp((r0-r1)*e2)*t; t=np.exp(r1*E)*(M.T@t); out=out+sg*sign*wt*(V@t)
    return out
Iint=2*((2-2*np.exp(-.5))-(4-6*np.exp(-.5)))
print('A. ring of 6 sites, field on one bond: bound 1 + O(t/U) for  (t/U)^2 |w((w_x-w_y) X_f)|^2 U / w(X_f [H,X_f]);  deviation |(w_z - 2I X_z) psi| U/t bounded')
for U in (8,40,200,800,-40):
    H=ham(3,3,U); E,V=eigh(H); psi=V[:,0]; wx=wop(2,U,E,V,psi,True); wy=wop(3,U,E,V,psi,False)
    a=np.array([(wx-wy)@(Sz[i]@psi) for i in range(n)]); Q=np.array([[ (Sz[i]@psi)@(H@(Sz[j]@psi))-E[0]*(Sz[i]@psi)@(Sz[j]@psi) for j in range(n)] for i in range(n)])
    q,u=eigh(Q); c=u.T@a; good=q>1e-9*q.max()/1; r=(c[good]**2/q[good]).sum()/abs(U)
    print('  U=%5d  ratio %.4f  null part %.1e  deviation x U %.3f   spin^2 per site %.4f%s'%(U,r,np.abs(c[~good]).max(),np.linalg.norm(wx-2*Iint*(Sz[2]@psi))*abs(U),(Sz[2]@psi)@(Sz[2]@psi),'   CONTROL U<0: no spins left, the field sees nothing' if U<0 else ''),flush=True)
# ---------- B. Fourier step
g=np.linspace(-np.pi,np.pi,601)[:-1]+np.pi/600; k1,k2=np.meshgrid(g,g); kk=np.hypot(k1,k2)
z=[np.ones_like(k1)+0j,np.exp(-1j*k1),np.exp(-1j*k2)]; df=np.maximum(np.maximum(abs(z[0]-z[1]),abs(z[0]-z[2])),abs(z[1]-z[2]))
c=(2*np.pi/3,-2*np.pi/3); zc=[1,np.exp(-1j*c[0]),np.exp(-1j*c[1])]
print('B. three classes: min over the zone of max|row_i-row_j|/|k| = %.3f (must be > 0), at the corner of the zone %.3f;  two classes: min |row_1-row_2| on the line k1=0 = %.1e (CONTROL, no bound)'%((df/kk).min(),max(abs(zc[0]-zc[1]),abs(zc[0]-zc[2]),abs(zc[1]-zc[2])),abs(np.exp(-0j)-1)))
def F2(k,N): return (np.sin(N*k/2)/(N*np.sin(k/2)))**2
for N in (8,16,32,64):
    m=4000; h=np.pi/m; q=(np.arange(m)+.5)*h; f=F2(q,N); S=0
    for i in range(0,m,50): S+=(f[i:i+50,None]*f[None,:]/np.hypot(q[i:i+50,None],q[None,:])).sum()
    print('   window %2d x %2d: n * int |F_n|^2/|k| = %.4f (bounded: error C/n);   d=1: int_{|k|>e} |F_n|^2/|k| for e=1e-2,1e-4,1e-6: %s (CONTROL, grows)'%(N,N,4*S*h*h/(2*np.pi)**2*N,' '.join('%.2f'%(2*np.trapezoid(F2(x,N)/x*x,np.log(x))/(2*np.pi)) for x in (np.exp(np.linspace(np.log(e),np.log(np.pi),4000)) for e in (1e-2,1e-4,1e-6)))),flush=True)
del k1,k2,kk,z,df; print('   peak so far MB %.0f'%peak(),flush=True)
# ---------- C. magnet: the spins at the cut and the left Hamiltonian generate everything on the left
P=[np.array([[0,1],[1,0]])/2+0j,np.array([[0,-1j],[1j,0]])/2,np.diag([.5,-.5])+0j]
def site(i,a,N): return np.kron(np.kron(np.eye(2**i),P[a]),np.eye(2**(N-1-i)))
def dim_alg(N,bonds,seeds):        # closure of {spins at seeds} under products with them and under [H_left, . ]
    n2=2**N; D=4**N; H=sum((site(i,a,N)@site(j,a,N) for i,j in bonds for a in range(3)),np.zeros((n2,n2),complex)); gen=[site(i,a,N) for i in seeds for a in range(3)]; Qm=np.zeros((D,D),complex); k=0
    def add(m):
        nonlocal k
        v=m.ravel().copy(); z=np.linalg.norm(v)
        for _ in range(2): v=v-Qm[:,:k]@(v.conj()@Qm[:,:k]).conj()
        if k<D and np.linalg.norm(v)>1e-9*max(1,z): Qm[:,k]=v/np.linalg.norm(v); k+=1
    add(np.eye(n2)+0j); i=0
    while i<k and k<D:
        m=Qm[:,i].reshape(n2,n2).copy(); i+=1; add(H@m-m@H)
        for g in gen: add(g@m)
    return k
# zigzag row: cut ends z1=1, z2=3; their left neighbours y0=0, y1=2, y2=4
print('C. algebra generated by two cut ends and the left Hamiltonian, zigzag of 5 spins: dimension %d of 1024 (full);  CONTROL, one cut end with two neighbours: %d of 64'%(dim_alg(5,[(0,1),(1,2),(2,3),(3,4)],[1,3]),dim_alg(4,[(0,1),(1,2)],[1])))
# ---------- D. several times with marks, ring of 6 spins: F = sum of left spins and marks, contact term
N=6; H=sum(site(i,a,N)@site((i+1)%N,a,N) for i in range(N) for a in range(3)).real; E,V=eigh(H); psi=V[:,0]; X=[eps[i]*site(i,2,N).real for i in range(N)]; A=np.array([V.T@(X[i]@psi) for i in range(N)]); L=E-E[0]
th=lambda i:5-i; lab=[0,1,2,3]; T=8; dl=.4                                 # labels 0,1,2 left spins, 3 = mark of the cut bond (2,3)
def cellint(l,i,j):
    if i!=j:
        m=abs(i-j); return np.where(l>1e-12,np.exp(-l*(m-1)*dl)*((1-np.exp(-l*dl))/np.where(l>1e-12,l,1))**2,dl*dl)
    return np.where(l>1e-12,2*(dl-(1-np.exp(-l*dl))/np.where(l>1e-12,l,1))/np.where(l>1e-12,l,1),dl*dl)
def form(contact):
    M=np.zeros((4*T,4*T))
    for p in lab:
        for q in lab:
            for i in range(T):
                for j in range(T): M[p*T+i,q*T+j]=(A[p]*A[th(q)]*cellint(L,i,j)).sum()+(contact*dl if p==q==3 and i==j else 0)
    return eigh((M+M.T)/2)[0].min()
print('D. ring of 6 spins, 8 time cells: smallest eigenvalue of the form with the contact term: %.2e (must be >= 0), without it: %.2e (CONTROL, must be < 0)'%(form(1),form(0)))
# the same with words: F = sum of f_i * (one or two operators, letters X_1, X_2 or marks of the cut bond (2,3), each smeared over one of 3 time cells)
U6=V.T; ops={('L',s,c):X[s] for s in (1,2) for c in (0,2)}; XX={(s,c):eps[s]*site(s,c,N).real for s in range(N) for c in (0,2)}; XE={k:U6@m@V for k,m in XX.items()}; om=U6@psi
lg,lw=np.polynomial.legendre.leggauss(9); lg=(lg+1)/2*dl; lw=lw/2*dl; cache={}
def cell(c):                 # operators smeared over one cell, ordered in time
    c=tuple(sorted(c))
    if c not in cache:
        if not c: cache[c]=np.diag(np.exp(-dl*L))
        elif len(c)==1: cache[c]=sum(w*np.exp(-(dl-u)*L)[:,None]*XE[c[0]]*np.exp(-u*L) for u,w in zip(lg,lw))
        else:
            r=0
            for A1,A2 in ((c[0],c[1]),(c[1],c[0])):
                for u,w in zip(lg,lw):
                    for x,wx in zip(lg/dl,lw/dl): r=r+w*wx*u*np.exp(-(dl-u)*L)[:,None]*((XE[A1]*np.exp(-(u-u*x)*L))@XE[A2])*np.exp(-u*x*L)
            cache[c]=r
    return cache[c]
lets=[('x',1,2),('x',2,0),('x',2,2),('m',2,0),('m',2,2)]; words=[((o,i),) for o in lets for i in range(3)]+[((o,i),(o2,j)) for o in lets[1:] for o2 in lets[1:] for i in range(3) for j in range(i+1,3)]
def val(rest,wt):            # rest: list of (site, component, cell)
    v=om
    for i in range(3): v=cell([(s,c) for s,c,k in rest if k==i])@v
    return wt*float(om@v)
def entry(f,g,contact):
    tot=0; mf=[(i,o) for i,o in enumerate(f) if o[0][0]=='m']; mg=[(i,o) for i,o in enumerate(g) if o[0][0]=='m']; prs=[(i,j) for i,o in mf for j,q in mg if o==q]
    for k in range(len(prs)+1):
        for S in itertools.combinations(prs,k):
            if len({a for a,_ in S})<k or len({b for _,b in S})<k: continue
            r=[((s if y=='x' else 5-s),c,i) for a,((y,s,c),i) in enumerate(f) if a not in {x[0] for x in S}]+[((5-s if y=='x' else s),c,i) for b,((y,s,c),i) in enumerate(g) if b not in {x[1] for x in S}]
            tot+=(contact*dl)**k*val(r,1.)
    return tot
def low2(contact): M=np.array([[entry(f,g,contact) for g in words] for f in words]); M=(M+M.T)/2; dg=np.sqrt(np.abs(np.diag(M)))+1e-300; return eigh(M/dg[:,None]/dg)[0].min()
res=[low2(1.),low2(0.)]
print('D2. words of one and two operators (%d words, 3 cells): smallest eigenvalue %.1e (must be >= 0);  without the contact terms %.1e (CONTROL, must be < 0)'%(len(words),*res),flush=True)
# ---------- E. sign rule: a wrong-sign term of second order in the window keeps all matrix elements >= 0
rot=np.diag(np.prod([[1 if (s>>(N-1-i))&1==0 or i%2==0 else -1 for s in range(2**N)] for i in range(N)],axis=0)); h=lambda i,j: rot@(np.eye(2**N)/4-sum(site(i,a,N)@site(j,a,N) for a in range(3)).real)@rot
ex=lambda K,s:(lambda e,v:(v*np.exp(s*e))@v.T)(*eigh(K)); K=sum(h(i,(i+1)%N) for i in range(N)); K0=h(3,4)+h(4,5); E02=rot@(site(0,0,N)@site(2,0,N)+site(0,1,N)@site(2,1,N)).real@rot*2
for s in (.5,.05): print('E. window %.2f: smallest matrix element of exp(-sH) - k s^2 E_02 exp(-sH0), k=1/8: %.1e (>= 0);  k=8: %.1e (CONTROL < 0)'%(s,*[(ex(K,s)-k*s*s*E02@ex(K0,s)).min() for k in (.125,8)]))
ok=res[0]>-1e-9 and res[1]<-1e-4 and form(1)>-1e-9 and form(0)<-1e-4; print('peak MB %.0f'%peak(),'ok' if ok else 'BAD'); sys.exit(0 if ok and peak()<280 else 3)
