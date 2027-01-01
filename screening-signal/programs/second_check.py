"""Second check, independent of the other programs: (1) long cylinders on a square grid with currents on the faces, (2) the disc 180 x 20 made of rings,
(3) lattice energies of the lemma by direct summation, (4) Ginzburg-Landau energy in the undisturbed field on irregular superconductors. Controls must fail."""
import numpy as np, resource, sys
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from scipy.special import ellipk, ellipe
from scipy.optimize import minimize
rng=np.random.default_rng(20270101)
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
# ---- 1: long cylinder, faces of a square grid carry current; the discrete theorem is exact
n=44; h=2/n; c=(np.arange(n)+.5)*h-1; X,Y=np.meshgrid(c,c,indexing='ij'); D=X**2+Y**2<1
idx=-np.ones((n+2,n+2),int); idx[1:-1,1:-1][D]=np.arange(D.sum()); N=D.sum(); area=N*h*h
faces=[]
for ax in (0,1):
    for i in range(n+1):
        for j in range(n):
            a=(i,j+1) if ax==0 else (j+1,i); b=(i+1,j+1) if ax==0 else (j+1,i+1)
            p,q=idx[a],idx[b]
            if p>=0 or q>=0: faces.append((p,q,i*h-1,c[j],ax))
F=np.array(faces); P=F[:,0].astype(int); Qn=F[:,1].astype(int); s=F[:,2]; t=F[:,3]; ax=F[:,4]
x=np.where(ax==0,s,t); y=np.where(ax==0,t,s); r=np.hypot(x,y)
def solve(k,src=0):
    g=1/np.maximum(np.abs(k),1e-9)*np.exp(-1j*np.angle(k)) if np.iscomplexobj(k) else 1/np.maximum(k,1e-9)
    d=np.zeros(N,g.dtype)+h*h; rhs=np.zeros(N,g.dtype)+src
    A=[];I=[];J=[]
    both=(P>=0)&(Qn>=0)
    np.add.at(d,P[P>=0],g[P>=0]); np.add.at(d,Qn[Qn>=0],g[Qn>=0])
    for o in (P,Qn):
        e=(o>=0)&~both; np.add.at(rhs,o[e],g[e])
    M=coo_matrix((np.r_[d,-g[both],-g[both]],(np.r_[np.arange(N),P[both],Qn[both]],np.r_[np.arange(N),Qn[both],P[both]]))).tocsc()
    b=spsolve(M,rhs); return (h*h*(1-b)).sum()
def quo(k,src=0,kk=None):
    m=solve(k,src); m=m.real; kk=k if kk is None else kk
    return (1/m-1/area)*(kk*h*h*s**2).sum()/4, m/area
def pattern():
    kind=rng.integers(5); th=np.arctan2(y,x); o=np.zeros(len(r),bool)
    if kind==0:
        for _ in range(rng.integers(1,5)): a=rng.uniform(.2,1); o|=abs(r-a)<rng.uniform(.02,.1)
    elif kind==1:
        for _ in range(rng.integers(2,7)): u=rng.uniform(0,np.pi); o|=abs(x*np.cos(u)+y*np.sin(u)-rng.uniform(-.9,.9))<.04
    elif kind==2:
        for _ in range(rng.integers(3,30)): u=rng.uniform(-1,1,2); o|=np.hypot(x-u[0],y-u[1])<rng.uniform(.05,.4)
    elif kind==3: o=r>rng.uniform(.3,.97)
    else: o=rng.random(len(r))<rng.uniform(.3,1)
    lam=10**rng.uniform(-1.6,.5); k=o/lam**2
    if rng.random()<.5: k=k*rng.uniform(.02,1,len(r))
    if rng.random()<.3: k=k*np.where(ax==0,1,rng.uniform(.01,1))
    return k
q=[];qv=[];qa=[];qc=[]
for it in range(200):
    k=pattern()
    if (k>0).sum()<30: continue
    a,f=quo(k); 
    if f<1e-7: continue
    q.append(a)
    v=np.zeros(N); v[rng.integers(0,N,5)]=rng.uniform(0,.3)*min(f,.5)
    a2,f2=quo(k,v); 
    if f2>0: qv.append(a2)
    a3,_=quo(k,-v); qa.append(a3)
    z=k*(1+1j*rng.uniform(0,6)); qc.append(quo(z,0,np.abs(z)**2/np.maximum(z.real,1e-30))[0])
q,qv,qa,qc=map(np.array,(q,qv,qa,qc))
print("1 cylinders",len(q),"min quotient %.5f"%q.min(),"below 1:",(q<1-1e-6).sum(),"| const 6 violated",(q<1.5).sum(),"| flux along field: min %.5f below %d"%(qv.min(),(qv<1-1e-6).sum()),"| control flux against: below 1:",(qa<1-1e-6).sum(),"| complex K: min %.5f below %d"%(qc.min(),(qc<1-1e-6).sum()))
# control: lambda assumed twice too long
print("  control, lambda taken twice too long: violated",(q/4<1).sum())
# ---- 2: disc 180 x 20 of rings
R,T=90.,20.; nr,nz=36,8; w,hh=R/nr,T/nz; ro,ze=[a.ravel() for a in np.meshgrid((np.arange(nr)+.5)*w,(np.arange(nz)+.5)*hh-T/2,indexing='ij')]
g2=(.2235*(w+hh))**2; a,b=ro[:,None],ro[None]; kk=4*a*b/((a+b)**2+(ze[:,None]-ze[None])**2+g2); kr=np.sqrt(kk)
G=np.sqrt(a*b)*((2/kr-kr)*ellipk(kk)-2/kr*ellipe(kk))   # inductance / mu0
v=np.pi*ro**2; vol=2*np.pi*ro*w*hh; V=np.pi*R*R*T
mD=v@np.linalg.solve(G,v); print("2 disc: mD/(VH) rings %.3f"%(mD/V), "smallest eig>0:",np.linalg.eigvalsh(G)[0]>0)
def md(wt,lam):   # wt fill of each cell
    i=np.where(wt>1e-12)[0]; A=G[np.ix_(i,i)]+np.diag(lam**2*2*np.pi*ro[i]/(w*hh*wt[i])); I=np.linalg.solve(A,v[i]); return v[i]@I,i,I
qs=[]
for it in range(200):
    wt=np.zeros(nr*nz); kind=rng.integers(3)
    W=wt.reshape(nr,nz)
    if kind==0: W[:,rng.random(nz)<.4]=rng.uniform(.001,1)
    elif kind==1: W[rng.random(nr)<.2,:]=rng.uniform(.001,1); W[-1]=rng.uniform(.0,1)
    else: wt[:]=(rng.random(nr*nz)<rng.uniform(.02,1))*rng.random(nr*nz)
    if wt.sum()==0: continue
    lam=10**rng.uniform(-1,1.5); m,_,_=md(wt,lam); qs.append((1/m-1/mD)*(ro**2*vol*wt).sum()/(4*lam**2))
qs=np.array(qs); print("  random discs",len(qs),"min %.5f"%qs.min(),"below 1:",(qs<1-1e-9).sum(),"const 6 violated",(qs<1.5).sum())
for tau in (.05,.1,.2,.228,.4):
    wt=np.full(nr*nz,1e-3); lam=.5
    for it in range(300):
        m,i,I=md(wt,lam); j=np.zeros(nr*nz); j[i]=abs(I); wt=np.maximum(j/j.max(),1e-9)*1.0
        lo,hi=-9,3
        if it%10 and it<290: wt=wt*sc; continue
        for _ in range(40):
            mid=(lo+hi)/2; lo,hi=(mid,hi) if md(wt*10**mid,lam)[0]<tau*mD else (lo,mid)
        sc=10**lo; wt=wt*sc
    m,i,I=md(wt,lam); print("  optimised layer m/mD %.3f: volume/(smallest allowed by (1)) %.3f"%(m/mD,(1/m-1/mD)*R*R*(vol*wt).sum()/(4*lam**2)))
sys.stdout.flush()
# ---- 3: lattice energies by direct sums
tau=np.exp(1j*np.pi/3); t2=tau.imag; qq=np.exp(2j*np.pi*tau); eta=np.exp(2j*np.pi*tau/24)*np.prod([1-qq**k for k in range(1,40)])
dl=.5*np.log(np.pi)+.75-np.log(2*np.pi*abs(eta)**2*np.sqrt(t2)); beta=sum(np.exp(-np.pi*abs(m+k*tau)**2/t2) for m in range(-9,10) for k in range(-9,10))
print("3 delta %.5f beta %.5f"%(dl,beta), "sum at x=.85 %.4f"%((1-.15*(1-np.log(.15)))/.85**2))
def gradG2(uu,vv,ell):  # |grad G| from -d/dz log theta1
    z=uu+vv*tau; d=np.pi/np.tan(np.pi*z)
    for k in range(1,25): d=d+4*np.pi*sum(np.exp(2j*np.pi*tau*k*l)*np.sin(2*np.pi*k*z) for l in range(1,25))
    # G=-ln|th|+pi y^2/t2 ; dG/dz = -d/2 + pi*y/(i t2)
    return abs(2*(-d/2+np.pi*z.imag/(1j*t2)))**2/ell**2
M=240; u1,v1=np.meshgrid((np.arange(M)+.5)/M-.5,(np.arange(M)+.5)/M-.5,indexing='ij')
worst=0
for b in (.005,.02,.05,.1,.15,.2,.22,.3):
    ell=np.sqrt(2*np.pi/b/t2); g=gradG2(u1,v1,ell); z=(u1+v1*tau); rr=ell*np.min([abs(z-m-k*tau) for m in(-1,0,1) for k in(-1,0,1)],0)
    c=np.sqrt(6); f=np.minimum(rr/c,1); e=((1-f**2)**2+2*(rr<c)/c**2+2*f**2*g).mean()
    form=b*(np.log(1/b)+np.log(2)-np.log(6)+1.5+2*dl+3*b-1.5*b*b); lll=1-(1-b)**2/beta
    print("  b %.3f direct %.5f formula %.5f LLL %.5f bound b(1-ln b) %.5f  short L %.5f"%(b,e,form,lll,b*(1-np.log(b)),b*(.41+3*b-np.log(b))))
bb=np.linspace(.0001,1,20000); best=np.where(bb<.22,np.log(1/bb)+.404+3*bb-1.5*bb**2,9e9); best=np.minimum(best,(1-(1-bb)**2/1.16)/bb); print("  min slack of L over b: %.5f"%((np.log(1/bb)+1)-best).min())
# ---- 4: Ginzburg-Landau in the undisturbed field (upper bound of the equilibrium energy), random S
def gl(mask,b,a,starts=2):
    nx,ny=mask.shape; xs=(np.arange(nx)-nx/2)*a; ys=(np.arange(ny)-ny/2)*a
    Ux=np.exp(1j*b*.5*ys[None,:]*a)*np.ones((nx,1)); Uy=np.exp(-1j*b*.5*xs[:,None]*a)*np.ones((1,ny))
    ex=mask[1:]&mask[:-1]; ey=mask[:,1:]&mask[:,:-1]; ii=np.where(mask); n0=len(ii[0])
    def f(z):
        p=np.zeros((nx,ny),complex); p[ii]=z[:n0]+1j*z[n0:]; r2=abs(p)**2
        dx=(p[1:]*Ux[1:]-p[:-1])*ex; dy=(p[:,1:]*Uy[:,1:]-p[:,:-1])*ey
        E=a*a*((1-r2)**2)[mask].sum()+2*((abs(dx)**2).sum()+(abs(dy)**2).sum())
        g=-4*a*a*(1-r2)*p*mask; g[1:]+=4*dx*Ux[1:].conj(); g[:-1]-=4*dx; g[:,1:]+=4*dy*Uy[:,1:].conj(); g[:,:-1]-=4*dy
        return E,np.r_[g[ii].real,g[ii].imag]
    out=[]
    for st in range(starts):
        out.append(minimize(f,.5*rng.standard_normal(2*n0),jac=True,method='L-BFGS-B',options=dict(maxiter=600)).fun)
    return min(out)/(b*(np.log(1/b)+1)*n0*a*a)
a=.5; m=72; xx,yy=np.meshgrid((np.arange(m)-m/2+.5)*a,(np.arange(m)-m/2+.5)*a,indexing='ij'); rr=np.hypot(xx,yy); res=[]
for b in (.03,.1,.3,.6):
    shapes={"disc":rr<17,"ring":(rr<17)&(rr>12),"layers":(abs((xx+20)%7-3)<1.6)&(rr<17),"network":((abs((xx+20)%8-4)<1)|(abs((yy+20)%8-4)<1))&(rr<17)}
    mk=np.zeros((m,m),bool)
    for _ in range(12): q0=rng.uniform(-15,15,2); mk|=np.hypot(xx-q0[0],yy-q0[1])<rng.uniform(1,5)
    shapes["grains"]=mk
    res.append([gl(s_,b,a) for s_ in shapes.values()]); print("4 b %.2f energy/bound"%b," ".join("%s %.3f"%(k_,v_) for k_,v_ in zip(shapes,res[-1]))); sys.stdout.flush()
    o=shapes["ring"]; print("   control: ring without vortices (first rise), energy/bound %.2f"%(((b*rr[o])**2/2).mean()/(b*(1-np.log(b)))))
print("  cases %d, largest %.3f"%(np.size(res),np.max(res))); print("peak %.0f MB"%peak())
