# Fourth, separately written check. Usage: mixed.py bar|plating|cool|decay|ident. Every part ends with PASS or stops with exit code 1. Method: lowest-order mixed (flux) elements on cubes, hybrid form: unknown = mean potential of every cell face;
# the currents are exactly conserved, so two-wire values are UPPER bounds (Thomson). Not used by the other programs.
import sys,time,resource,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sl
from scipy.optimize import linprog
T0=time.time()
def peak():
    p=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if p>280: print("STOP memory",p); sys.exit(3)
    return p
B=np.kron(np.eye(3),np.array([[4.,2],[2,4]]))-np.ones((6,6))
def ok(name,c):
    print('  %s %s'%('PASS' if c else 'FAIL',name),flush=True)
    if not c: sys.exit(1)
class Mix:
    def __init__(s,n):   # n=(nx,ny,nz) cells, edge h=1/ny
        s.n=n; nx,ny,nz=n; s.h=1/ny; s.nc=nx*ny*nz; I,J,K=np.indices(n); s.I,s.J,s.K=I,J,K
        ox=0; oy=(nx+1)*ny*nz; oz=oy+nx*(ny+1)*nz; s.nf=oz+nx*ny*(nz+1)
        s.fx=lambda i,j,k:(i*ny+j)*nz+k; s.fy=lambda i,j,k:oy+(i*(ny+1)+j)*nz+k; s.fz=lambda i,j,k:oz+(i*ny+j)*(nz+1)+k
        s.F=np.stack([s.fx(I,J,K),s.fx(I+1,J,K),s.fy(I,J,K),s.fy(I,J+1,K),s.fz(I,J,K),s.fz(I,J,K+1)],-1).reshape(-1,6)
    def electrodes(s,E):
        s.ne=len(E); m=np.full(s.nf,-1)
        for a,e in enumerate(E): m[np.ravel(e)]=a
        free=np.where(m<0)[0]; m[free]=s.ne+np.arange(len(free)); s.G=m[s.F]; s.N=s.ne+len(free)
        s.r=np.repeat(s.G,6,1).ravel(); s.c=np.tile(s.G,(1,6)).ravel(); return s
    def pot(s,x):        # potentials for unit current e->last electrode, x=ln rho per cell; returns Z matrix and potentials
        v=(s.h*np.exp(-x)[:,None]*B.ravel()).ravel(); A=sp.csc_matrix((v,(s.r,s.c)),shape=(s.N,)*2)
        g=s.ne-1; keep=np.r_[0:g,g+1:s.N]; A=A[keep][:,keep]; b=np.zeros((s.N-1,g)); b[range(g),range(g)]=1
        lu=sl.splu(A.tocsc(),permc_spec='MMD_AT_PLUS_A',diag_pivot_thresh=0.,options=dict(SymmetricMode=True)); u=np.zeros((s.N,g)); u[keep]=lu.solve(b); return u
    def read(s,x,Q,grad=False):  # Q: list of (i,j,k,l)
        u=s.pot(x); z=np.zeros((s.N,1)); u=np.hstack([u,z]); R=[]; D=[]
        for i,j,k,l in Q:
            p=u[:,i]-u[:,j]; R.append(p[k]-p[l])
            if grad: q=u[:,k]-u[:,l]; D.append(s.h*np.exp(-x)*np.einsum('ca,ab,cb->c',p[s.G],B,q[s.G]))
        return (np.array(R),np.array(D)) if grad else np.array(R)
Q3=[(0,1,2,3),(0,2,1,3),(0,3,1,2)]; W2=[(i,j,i,j) for i in range(4) for j in range(i+1,4)]
def barnet(m,L=3):
    s=Mix((L*m,m,m)); nx,ny,nz=s.n; j,k=np.indices((m,m)); w=m//8; pt=lambda x0:s.fz(*[a+b for a,b in zip(np.indices((2*w,2*w)),(x0*m-w,m//2-w))],nz)
    return s.electrodes([s.fx(0,j,k),s.fx(nx,j,k),pt(1),pt(2)])
def bar():
    s=barnet(8); rng=np.random.default_rng(5); x0=np.zeros(s.nc); u=s.read(x0,Q3+W2); print("BAR 3x1x1, full end faces, voltage patches 1/4x1/4 one width apart; uniform: readings",np.round(u[:3],4)," R12=%.6f (exact 3)"%u[3])
    x=rng.random(s.nc)*2; e=1e-5; c=777; r,g=s.read(x,Q3[:2],True); xp=x.copy(); xp[c]+=e; xm=x.copy(); xm[c]-=e; print("  gradient check %.1e"%abs((s.read(xp,Q3[:2])-s.read(xm,Q3[:2]))/(2*e)-g[:,c]).max())
    best=None
    for seed in range(3):
        rng=np.random.default_rng(seed); cap=np.log(200); x=cap*rng.random(s.nc); c=cap; d=.6; good=None
        for it in range(70):
            r,g=s.read(x,Q3[:2],True)
            if abs(r).max()<1e-7 and (good is None or x.max()<good[0].max()-1e-4): good=(x.copy(),)
            # smallest c with r+g dx=0, 0<=x+dx<=c, |dx|<=d (slack for infeasible steps)
            n=s.nc; A=sp.hstack([sp.identity(n),-np.ones((n,1)),sp.csr_matrix((n,4))]); Ae=np.hstack([g,np.zeros((2,1)),np.array([[1.,-1,0,0],[0,0,1,-1]])])
            o=linprog(np.r_[np.full(n,1e-7),1,1e3*np.ones(4)],A_ub=A.tocsr(),b_ub=np.zeros(n),A_eq=Ae,b_eq=-r+g@x,bounds=[(max(0,a-d),a+d) for a in x]+[(0,cap)]+[(0,None)]*4,method='highs')
            if o.status: d/=2; continue
            x=o.x[:n]; d=max(d*.93,.004)
            if it>45: d=min(d,.02)
            if time.time()-T0>75*(seed+1): break
        # exact end: least-norm steps, clipped
        for _ in range(30):
            r,g=s.read(x,Q3[:2],True); f=(x>0)&(x<x.max()); G=g*f; x=np.clip(x-G.T@np.linalg.solve(G@G.T,r),0,x.max())
            if abs(r).max()<1e-12: break
        v=s.read(x,Q3+W2); C=np.exp(x.max()-x.min()); print("  start %d: contrast %.1f, readings %s, two-wire end to end R A/l = %.3f (must be >= 1)"%(seed,C,np.array2string(v[:3],precision=1),v[3]/3),flush=True)
        if abs(v[:3]).max()<1e-9 and (best is None or C<best[0]): best=(C,x)
        peak()
        if time.time()-T0>170: break
    C,x=best; p=np.random.default_rng(9).permutation(s.nc); print("  control, same blocks shuffled: readings",np.round(s.read(x[p],Q3),3)); y=x.copy(); y[x<.3]-=np.log(10); v=s.read(y,Q3+W2)
    print("  control, good blocks ten times better (rho_min=0.1): R A/l = %.3f"%(v[3]/3)); ok('bar',C<25 and abs(s.read(x,Q3)).max()<1e-9 and s.read(x,W2)[0]>=3 and abs(s.read(x[p],Q3)).max()>.1 and v[3]/3<1); print("  peak %.0f MB %.0f s"%(peak(),time.time()-T0))
def plating():   # uniform bar, L=5, width 1, plating climbs by c on all four sides; and wire on a part of the end face only
    m=8; s=Mix((5*m,m,m)); nx,ny,nz=s.n; j,k=np.indices((m,m)); good=True; print("PLATING uniform bar 5x1x1, rho=1: R A/l with l end to end, and with l between the edges of the plating")
    for c in (0,1,2,4,8):
        E=[]
        for end in (0,1):
            i,a=np.indices((c,m)); i=i if end==0 else nx-1-i; E.append(np.concatenate([np.ravel(z) for z in (s.fx(0 if end==0 else nx,j,k),s.fy(i,0,a),s.fy(i,ny,a),s.fz(i,a,0),s.fz(i,a,nz))]))
        s.electrodes(E); R=s.read(np.zeros(s.nc),[(0,1,0,1)])[0]; good&=(R/(5-2*c/m)>=1-1e-9) and (c==0 or R/5<1); print("  climbs %.3f: %.4f  %.4f"%(c/m,R/5,R/(5-2*c/m)))
    for w in (8,4,2):
        q=slice(m//2-w//2,m//2+w//2); s.electrodes([s.fx(0,j,k)[q,q],s.fx(nx,j,k)[q,q]]); good&=s.read(np.zeros(s.nc),[(0,1,0,1)])[0]/5>=1-1e-9; print("  only the central part %.3f x %.3f of each end face touched: %.4f"%(w/m,w/m,s.read(np.zeros(s.nc),[(0,1,0,1)])[0]/5))
    ok('plating',good)
def sixwires(m,drop=0):
    s=Mix((m,m,m)); q=2; i,j=np.indices((q,q)); c=m-q; s.electrodes([s.fz(i+a*c,j+b*c,m) for a,b in ((0,0),(1,0),(1,1),(0,1))]); I,J,K=s.I,s.J,s.K
    w=np.zeros(s.n,int); cor=lambda a,b:(I>=c if a else I<q)&(J>=c if b else J<q); zA,zB=m//2+1,m//4
    w[(abs(I-J)<=1)&(K==zA)]=2; w[(cor(0,0)|cor(1,1))&(K>=zA)]=2
    if not drop: w[(abs(I+J-m+1)<=1)&(K==zB)]=3; w[(cor(1,0)|cor(0,1))&(K>=zB)]=3
    else: w[cor(1,0)|cor(0,1)]=np.where(K[cor(1,0)|cor(0,1)]>=m-2,3,0)
    rim=((I<q)|(I>=c)|(J<q)|(J>=c))&(K>=m-2); w[rim&~(cor(0,0)|cor(0,1)|cor(1,0)|cor(1,1))]=1; return s,w.ravel()
metal=lambda T:.05+.95*T/300; matrix=lambda T:1000*np.exp(np.log(1e5)/(1+np.exp(T-150.)))
def cool():
    m=12; TT=(300,250,200,170,160,155,153,152,151,150,149,148,147,145,120,80)
    for drop in (0,1):
        s,w=sixwires(m,drop); met=w>0; f=lambda y,C=1e10:s.read(np.where(met,y*(w==1),np.log(C)),Q3); ys=np.linspace(-4,6,11); a=[f(y)[0] for y in ys]; t=[k for k in range(10) if a[k]*a[k+1]<0]
        if not t: print("COOL control, one diagonal wire left out: reading 12,34 at contrast 1e10 for rim factors e^-4..e^6 never changes sign: least |largest reading| %.3f"%min(abs(f(y)).max() for y in ys)); ok('cooling: without one wire no zero',drop==1); continue
        lo,hi=ys[t[0]],ys[t[0]+1]; sl_=np.sign(a[t[0]])
        for _ in range(45): md=(lo+hi)/2; lo,hi=(md,hi) if f(md)[0]*sl_>0 else (lo,md)
        y=(lo+hi)/2; print("COOL cube m=%d, mixed elements, wires %.1f%% of volume, rim factor %.3f; readings at 1e10:"%(m,100*met.mean(),np.exp(y)),f(y))
        def curve(dy,full=False):
            o=[]
            for T in TT:
                v=s.read(np.where(met,np.log(metal(T))+(y+dy)*(w==1),np.log(matrix(T))),Q3+W2); o.append((abs(v[:3]).max(),v[3:].min()))
            return np.array(o)
        c=curve(0); print("  T            "," ".join("%8g"%T for T in TT)); print("  largest      "," ".join("%8.2g"%v for v in c[:,0])); print("  least 2-wire "," ".join("%8.3g"%v for v in c[:,1])); print("  rho_max/rho_min"," ".join("%7.1e"%(matrix(T)/(metal(T)*min(1,np.exp(y)))) for T in TT))
        print("  reading falls at every step: %s; largest step of the least two-wire value up: %.4f"%((np.diff(c[:,0])<0).all(),max(0,np.diff(c[:,1]).max())))
        for e in (1e-4,1e-3,1e-2,2e-2,5e-2):
            o=curve(np.log(1+e))[:,0]; k=o.argmin(); print("  rim wires off by %g%%: lowest %.2g of the 300 K value at %g K, at 80 K %.2g"%(100*e,o[k]/o[0],TT[k],o[-1]/o[0]),flush=True)
        ok('cooling',drop==0 and (np.diff(c[:,0])<0).all() and (np.diff(c[:,1])<=0).all() and c[6,0]/c[12,0]>1e4 and c[12,1]/c[6,1]>.96)
    print("  peak %.0f MB %.0f s"%(peak(),time.time()-T0))
def decay():   # largest ratio <J,NJ>/int rho J^2 over closed currents on the six-wire cube (m=8), loops on a cell network
    m=8; h=1/m; s,w=sixwires(m); w=w.reshape(s.n); idx=np.arange(m**3).reshape((m,)*3); P=[];A=[];Bb=[]
    for d in range(3):
        a=idx.take(range(m-1),d).ravel(); b=idx.take(range(1,m),d).ravel(); c=np.stack(np.unravel_index(a,(m,)*3),1).astype(float); c[:,d]+=.5; P.append(c);A.append(a);Bb.append(b)
    nf=[len(a) for a in A]; N=np.zeros((sum(nf),)*2); o=0
    for d in range(3):
        D=np.linalg.norm(P[d][:,None]-P[d][None],axis=2); np.fill_diagonal(D,1/1.88231); N[o:o+nf[d],o:o+nf[d]]=h/(4*np.pi*D); o+=nf[d]
    a=np.concatenate(A); b=np.concatenate(Bb); n=len(a); Dv=np.zeros((m**3,n)); Dv[a,range(n)]=1; Dv[b,range(n)]=-1
    U,S,Vt=np.linalg.svd(Dv,full_matrices=True); Z=Vt[(S>1e-9).sum():].T; NZ=Z.T@N@Z; del U,Vt
    def lam(rho): r=(rho[a]+rho[b])/2/h; L=np.linalg.cholesky(Z.T@(r[:,None]*Z)); X=np.linalg.solve(L,NZ); X=np.linalg.solve(L,X.T); return np.linalg.eigvalsh((X+X.T)/2)[-1]
    X=(np.concatenate(P)+.5)*h-.5; d=np.repeat(range(3),nf); g=np.zeros(n); g[d==1]=X[d==1,0]; g[d==0]=-X[d==0,1]; g*=h/2; gz=Z.T@g; pol=gz@np.linalg.solve(NZ,gz)
    one=np.ones(m**3); vr=(3/(4*np.pi))**(1/3); print("DECAY unit cube, uniform: lambda=%.4f; Theorem 6 allows 4a^2/pi^2=%.4f, ball around it b^2/pi^2=%.4f; frozen moment per field %.3f <= 2 pi b^3 = %.3f"%(lam(one),4*vr**2/np.pi**2,.75/np.pi**2,pol,2*np.pi*.75**1.5))
    ww=w.ravel(); out=[]; TT=(300,200,160,153,151,150,149,147,120,80)
    for T in TT: out.append([lam(np.where(ww>0,metal(T),matrix(T))),lam(np.where(ww>0,metal(T)*(1e-5 if T<150 else 1),matrix(T)))])
    print("  T            "," ".join("%8g"%T for T in TT)); print("  decay time, false-zero sample         "," ".join("%8.3g"%v[0] for v in out)); print("  control, wires really drop by 1e5     "," ".join("%8.3g"%v[1] for v in out)); print("  Theorem 6 bound 4a^2/(pi^2 rho_min)    "," ".join("%8.3g"%(4*vr**2/np.pi**2/metal(T)) for T in TT)); ok('decay',lam(one)<.75/np.pi**2 and pol<2*np.pi*.75**1.5 and all(v[0]<4*vr**2/np.pi**2/metal(T) for v,T in zip(out,TT)) and out[7][0]/out[3][0]<1.04 and out[6][1]/out[5][1]>1e4); print("  peak %.0f MB %.0f s"%(peak(),time.time()-T0))
def ident():     # dimension of the patterns allowed by the identities, with and without additivity, against n(n-3)/2
    from itertools import permutations
    for n in (4,5,6):
        ix={q:i for i,q in enumerate(permutations(range(n),4))}; E=lambda t:[t]; rows=[]; add=[]
        def row(*t): v=np.zeros(len(ix)); [v.__setitem__(ix[q],v[ix[q]]+c) for c,q in t]; return v
        for (i,j,k,l) in ix:
            rows+=[row((1,(i,j,k,l)),(-1,(k,l,i,j))),row((1,(i,j,k,l)),(1,(i,j,l,k))),row((1,(i,j,k,l)),(1,(i,k,l,j)),(1,(i,l,j,k)))]
            add+=[row((1,(i,j,k,l)),(1,(i,j,l,p)),(-1,(i,j,k,p))) for p in range(n) if p not in (i,j,k,l)]
        rk=lambda M:len(ix)-np.linalg.matrix_rank(np.array(M).T@np.array(M)); print("IDENT n=%d: exchange+sum rule leave %d free numbers, with additivity %d, the theorem gives n(n-3)/2=%d"%(n,rk(rows),rk(rows+add),n*(n-3)//2)); ok('identities n=%d'%n,rk(rows+add)==n*(n-3)//2 and (n==4 or rk(rows)>n*(n-3)//2))
{'bar':bar,'plating':plating,'cool':cool,'decay':decay,'ident':ident}[sys.argv[1]]()
