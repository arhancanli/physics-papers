# Program 2 for whole intervals of x, stage 2 (no import from program 1). All real x=x0+D u, |u|<=1. S_x: Chebyshev interpolation in u through the node surfaces.
# Remainder in x: Bernstein ellipse of parameter rho (4 M rho^-N/(rho-1)), M bounded through the TRUE potentials (kernel 1/|X-X'| continued to complex x); Lipschitz constants by exact divided differences
# (sin k th - sin k th')/(2 sin((th-th')/2)); geometry for real x directly on boxes in (theta,u); sums of Chebyshev x cosine series instead of Taylor coefficients.
# usage: x2join.py CELL.json NODEFOLDER [rho=8 Ns=50 noS=1 half=1 shiftx=1e-4]
import sys,os,json,pickle,math,time,resource
import numpy as np
from flint import arb,arb_mat,ctx
ctx.prec=220; PI=arb.pi(); t00=time.time(); f=lambda a: float(a.mid()) if isinstance(a,arb) else float(a)
def out(*a):
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3); print(*a,'[%.0f s, %.0f MB]'%(time.time()-t00,m),flush=True)
    if 0<float(os.environ.get('MEMMAX','0'))<m: print('MEMORY LIMIT'); sys.exit(9)
U=lambda a: arb(a.upper()) if isinstance(a,arb) else arb(a); L=lambda a: arb(a.lower()); UF=lambda a: math.nextafter(float(U(a).mid()),math.inf)*(1+1e-13); dy=lambda v: arb(int(v[0]))*arb(2)**int(v[1])
opt=dict(a.split('=') for a in sys.argv[3:]); c=json.load(open(sys.argv[1])); N=c['N']; names=c['nodes']
if 'half' in opt: names=names[::2]; N//=2
O=[pickle.load(open(os.path.join(sys.argv[2],n+'.pkl'),'rb')) for n in names]; [o.pop('Z',None) for o in O]; x0,D=dy(c['x0']),dy(c['D']); X=[dy(o['x']) for o in O]
if 'shiftx' in opt: x0=x0+arb(opt['shiftx'])   # control: node surfaces used at the wrong x
for j in range(N+1): assert bool(abs(X[j]-x0-D*(PI*j/N).cos())<arb(10)**-55)
assert bool(X[0]==x0+D) and bool(X[N]==x0-D)
K=max(o['K'] for o in O); CH=arb_mat([[(PI*n*j/N).cos()*2/N*(arb(1)/2 if j in (0,N) else 1)*(arb(1)/2 if n in (0,N) else 1) for j in range(N+1)] for n in range(N+1)]); cheb=lambda R: CH*arb_mat(R)
Leb=1+2/PI*(arb(N+1)).log()
# ---- class of centre-radius numbers on numpy arrays (real or complex centres), rounding covered by a relative 1e-14 per operation
class I:
    def __init__(s,c,r=0.): s.c=np.asarray(c); s.r=np.asarray(r,float)+1e-14*np.abs(s.c)
    def _(s,o): return o if isinstance(o,I) else I(o)
    def __add__(s,o): o=s._(o); return I(s.c+o.c,s.r+o.r+1e-14*(np.abs(s.c)+np.abs(o.c)))
    __radd__=__add__
    def __neg__(s): return I(-s.c,s.r)
    def __sub__(s,o): return s+(-s._(o))
    def __rsub__(s,o): return s._(o)-s
    def __mul__(s,o): o=s._(o); return I(s.c*o.c,(np.abs(s.c)*o.r+np.abs(o.c)*s.r+s.r*o.r)*(1+1e-14))
    __rmul__=__mul__
    def inv(s): a=np.abs(s.c); assert (a-s.r).min()>0,'division'; return I(1/s.c,s.r/(a*(a-s.r))*(1+1e-13))
    def sqrt(s): assert (s.c.real-s.r).min()>0,'sqrt'; q=np.sqrt(s.c); return I(q,s.r/q.real*(1+1e-13))
    def sup(s): return float((np.abs(s.c)+s.r).max())*(1+1e-13)
    def mag(s): return (np.abs(s.c)+s.r)*(1+1e-13)
    def lohi(s): return float((s.c.real-s.r).min()),float((s.c.real+s.r).max())
# ---- base functions of the surfaces: Chebyshev in u x cosine in theta
Q=K+3; TQ=[(PI*(2*i+1)/(2*Q)).cos() for i in range(Q)]; PL=[]
for t in TQ:
    p=[arb(1),t]
    for k in range(1,K): p.append((t*p[k]*(2*k+1)-p[k-1]*k)/(k+1))
    PL.append(p)
L2C=arb_mat([[(PI*k*(2*i+1)/(2*Q)).cos()*(2 if k else 1)/Q for i in range(Q)] for k in range(K+1)])*arb_mat(PL)   # Legendre -> cosine coefficients
def dleg(v):   # Legendre coefficients of the derivative
    o=[arb(0)]*len(v); s=[arb(0),arb(0)]
    for k in range(len(v)-2,-1,-1): s[(k+1)%2]=s[(k+1)%2]+v[k+1]; o[k]=s[(k+1)%2]*(2*k+1)
    return o
pad=lambda v: [dy(a) for a in v]+[arb(0)]*(K+1-len(v)); BA={}
for nm,key in (('b','b'),('z','z')):
    V=[pad(o[key]) for o in O]
    for der in range(5): BA[nm+(str(der) if der else '')]=cheb(V)*L2C.transpose(); V=[dleg(v) for v in V]
lamc=cheb([[dy(o['lam'])] for o in O]); fl_=lambda M: np.array([[f(M[i,j]) for j in range(M.ncols())] for i in range(M.nrows())]); BF={k:fl_(v) for k,v in BA.items()}; nn=np.arange(N+1); kk_=np.arange(K+1)
def box(C,th,ht,uu,hu,ks,sin=False):   # C: (n,k) coefficients; values on theta-boxes x u-boxes
    T=np.cos(np.outer(np.arccos(np.clip(uu,-1,1)),np.arange(len(C)))); R=T@C; A=np.abs(C); w=hu*(np.arange(len(C))**2)@A; E=(np.sin if sin else np.cos)(np.outer(ks,th)); return I(R@E,(ht*((np.abs(R)+w)@ks))[:,None]+w.sum()+1e-13*np.abs(R).sum(1)[:,None])
def geo(b,t,s,need=0):   # t=cos theta, s=sin theta as I; b: dict of base values
    R2=s*s; A=t*b['b']-R2*b['b1']; Ap=b['b']+3*t*b['b1']-R2*b['b2']; g2=A*A+R2*b['z1']*b['z1']; g=g2.sqrt(); ig=g.inv(); ib=b['b'].inv(); o=dict(g=g,A=A); z1,z2=b['z1'],b['z2']; i2=ig*ig; g2h=A*Ap-t*z1*z1+R2*z1*z2
    o['z']=b['z']; o['nr']=z1*ig; o['nz']=A*ig; o['k2']=z1*ig*ib; nk=R2*Ap*z1-(R2*z2-t*z1)*A; o['k1']=nk*ig*i2; o['H']=o['k1']+o['k2']; o['K']=o['k1']*o['k2']; o['xn']=(R2*b['b']*z1+b['z']*A)*ig; o['mu']=b['b']*g; o['h']=b['b']*ig; o['x2']=R2*b['b']*b['b']+b['z']*b['z']; o['rho2']=R2*b['b']*b['b']
    o['h1']=(b['b1']*g2-b['b']*g2h)*ig*i2; o['eh']=(z1*z1-b['b']*b['b']-2*t*b['b']*b['b1']+R2*b['b1']*b['b1'])*ig*ib
    if need: App=4*b['b1']+5*t*b['b2']-R2*b['b3']; nkp=-2*t*Ap*z1+R2*App*z1+R2*Ap*z2-(-2*t*z2+R2*b['z3']-z1-t*z2)*A-(R2*z2-t*z1)*Ap; o['kp1']=(nkp*g2-3*nk*g2h)*i2*i2*i2; o['kp2']=(z2*g2*b['b']-z1*(g2h*b['b']+g2*b['b1']))*i2*i2*ib*ib   # dk/ds = (dk/dt)/g
    return o
# ---- line count (criterion of the text) on boxes, from the equator to the pole
nT=500; nU=32; ht=math.pi/2/nT/2; th=math.pi/2-(2*np.arange(nT)+1)*ht; hu=1/nU; uu=(2*np.arange(nU)+1)/nU-1; ct=I(np.cos(th)[None,:],ht); st=I(np.sin(th)[None,:],ht); Bx={k:box(v,th,ht*1.0001,uu,hu*1.0001,kk_) for k,v in BF.items()}
b2=[sum((math.comb(k,i)*(Bx['b'+(str(i) if i else '')]*Bx['b'+(str(k-i) if k-i else '')]) for i in range(k+1)),I(0.)) for k in range(5)]; F=[None]+[(1-ct*ct)*b2[k]-2*k*ct*b2[k-1]-(k*(k-1)*b2[k-2] if k>1 else 0.) for k in range(1,5)]; zz=[None]+[Bx['z%d'%k] for k in range(1,5)]
N0=F[2]*zz[1]-F[1]*zz[2]; dN=F[3]*zz[1]-F[1]*zz[3]; ddN=F[4]*zz[1]+F[3]*zz[2]-F[2]*zz[3]-F[1]*zz[4]; N1=dN*zz[1]-3*N0*zz[2]; dN1=ddN*zz[1]+dN*zz[2]-3*dN*zz[2]-3*N0*zz[3]; N2=dN1*zz[1]-4*N1*zz[2]; neg=lambda a: (a.c+a.r)<0
assert (zz[1].c-zz[1].r).min()>0; ok1=neg(N0)|neg(N1); start=np.argmax(ok1,axis=1); 
for a in range(nU): assert ok1[a].any() and ok1[a,start[a]:].all() and neg(N2)[a,:start[a]].all(),'line count %d'%a
out('line count: at most 4 points on every line, for all x of the cell; the first %d of %d theta-boxes from the equator by the second derivative'%(start.max(),nT))
# ---- Lipschitz constants of the fields X_n (coefficient of T_n(u)) against the chord of S_x0
def trig(C,odd):   # rho=b sin: sin series from the cosine series of b
    o=np.zeros((C.shape[0],C.shape[1]+1))
    for k in range(C.shape[1]):   # cos k th sin th = (sin (k+1)th - sin (k-1)th)/2
        o[:,k+1]+=C[:,k]/2
        if k>=1: o[:,k-1]-=C[:,k]/2 if k>1 else 0
        if k==0: o[:,1]+=C[:,0]/2
    return o
Rs=trig(BF['b'],1); Zc=np.hstack([BF['z'],np.zeros((N+1,1))]); T0=np.array([math.cos(n*math.pi/2) for n in range(N+1)]); T0[1::2]=0; ks=np.arange(K+2)
gs,gd=300,150; hs,hd=math.pi/gs/2,math.pi/2/gd/2; sg=(2*np.arange(gs)+1)*hs; de=(2*np.arange(gd)+1)*hd; Sd=np.sin(np.outer(ks,de))/np.sin(de); Cs,Ss=np.cos(np.outer(ks,sg)),np.sin(np.outer(ks,sg))
def dd(r,z_): v=np.sqrt(((r[:,None]*Sd).T@Cs)**2+((z_[:,None]*Sd).T@Ss)**2); w=ks**2*hs+ks**2/2*hd; return v,math.hypot((abs(r)*w).sum(),(abs(z_)*w).sum())
v0,e0=dd(T0@Rs,T0@Zc); assert (v0-e0).min()>0; thb=np.linspace(0,math.pi/2,601); hb=math.pi/2400; b0=T0@BF['b']; bv=lambda r: (np.abs(r@np.cos(np.outer(kk_,thb))),hb*(np.abs(r)*kk_).sum()); q0,qe=bv(b0); LI=[0.]
for n in range(1,N+1): v,e=dd(Rs[n],Zc[n]); p,pe=bv(BF['b'][n]); LI.append(max(((v+e)/(v0-e0)).max(),((p+pe)/(q0-qe)).max())*(1+1e-10)+1e-13)
out('Lipschitz constants of the Chebyshev fields',' '.join('%.1e'%a for a in LI))
# ---- bounds on the ellipse
gT=120; gh=math.pi/4/gT; tg=(2*np.arange(gT)+1)*gh; tI=I(np.cos(tg)[None,:],gh); sI=I(np.sin(tg)[None,:],gh); JOB=sorted([k for k in O[0]['S'] if isinstance(k,tuple)]); G0=geo({k:box(v,tg,gh*1.0001,np.array([0.]),1e-15,kk_) for k,v in BF.items()},tI,sI)
def ylm(m,lmax,t):
    c_=arb(1)
    for k in range(1,m+1): c_*=arb(2*k+1)/(2*k)
    y=[(c_/2).sqrt()]; y.append(t*y[0]*arb(2*m+3).sqrt())
    for l in range(m+2,lmax+1): y.append((t*y[-1]-y[-2]*(arb((l-1)**2-m*m)/(4*(l-1)**2-1)).sqrt())*(arb(4*l*l-1)/(l*l-m*m)).sqrt())
    return y
YS={k:np.array([UF(abs(ylm(k[0],k[2],arb(math.cos(a))+arb(0,arb(gh)))[k[2]-k[0]]))*min(1.,math.sin(a)+gh)**k[0] for a in tg]) for k in JOB}
def ellipse(rho):
    An=(rho**nn+rho**(-1.*nn))/2; l=sum((An[n]+abs(T0[n]))*LI[n] for n in range(1,N+1))*(1+1e-9); de_=1-2*l-l*l
    if de_<=0.02: return None
    nc=48; hp=math.pi/2/nc; ph=(2*np.arange(nc)+1)*hp; w=rho*np.exp(1j*ph); Tn=(w[:,None]**nn+w[:,None]**(-1.*nn))/2; B={}
    for k,C in BF.items():
        R=Tn@C; A=np.abs(C); wv=hp*((nn*An)@A); B[k]=I(R@np.cos(np.outer(kk_,tg)),(gh*1.0001*((np.abs(R)+wv)@kk_))[:,None]+wv.sum())
    try:
        assert (B['b'].c.real-B['b'].r).min()>0; o=geo(B,tI,sI)
    except AssertionError: return None
    rt=(o['mu']*G0['mu'].inv()).mag(); s1=np.minimum(1,np.sin(tg)+gh)[None,:]; Th=O[N//2]['Lam']/math.sqrt(de_)*(1+1e-12); S=dict(xn=Th*(rt*o['xn'].mag()).max(),nz=Th*(rt*o['nz'].mag()).max(),nr=Th*(rt*s1*o['nr'].mag()).max(),one=Th*rt.max())
    xq=(rho+1/rho)/2; kR=f(15*(x0+D*xq)/(2*PI))*(1+1e-12); q={k:o[k].sup() for k in ('H','k1','k2','mu','h','h1','eh','x2','xn','z','nz')}; q['nr']=float((s1*o['nr'].mag()).max()); q['rho']=float((s1*B['b'].mag()).max())
    v=(S['xn']+q['rho']*S['nr']+q['z']*S['nz'])/2; dv=q['nr']*S['nr']+q['nz']*S['nz']; W=q['k1']**2+q['k2']**2+kR*dv; lr=sum(An[n]*abs(f(lamc[n,0])) for n in range(N+1)); M=dict(res=q['H']+kR*v+lr,U=q['mu']*W,en=q['mu']*(math.pi/15*q['x2']*q['xn']+(v*q['xn']/3+q['x2']*dv/6)/2),S1=S['one'],mu=q['mu'],h=q['h'],h1=q['h1'],eh=q['eh'])
    for k in JOB: M[k]=q['mu']*Th*(rt*YS[k][None,:]).max()
    return dict(rho=rho,l=l,Th=Th,M=M,rem=4*rho**(-1.*N)/(rho-1)*(1+1e-9))
best=None
for rho in ([float(opt['rho'])] if 'rho' in opt else (5,6,7,8,9,10,11,12,14,16)):
    e=ellipse(float(rho))
    if e and (best is None or e['rem']*e['M']['res']<best['rem']*best['M']['res']): best=e
assert best,'no admissible ellipse'; out('ellipse rho=%.0f (real half axis %.4f in x): Lipschitz constant %.3f, sup S[1] <= %.1f, sup|residual| <= %.0f, remainder factor %.1e'%(best['rho'],f(D)*(best['rho']+1/best['rho'])/2,best['l'],best['Th'],best['M']['res'],best['rem']))
E={k:UF(Leb*arb(max(o['S'][k][2] for o in O))+arb(best['rem'])*arb(best['M'][k])) for k in O[0]['S']}; eps0=UF(Leb*arb(max(o['res'] for o in O))+arb(best['rem'])*arb(best['M']['res']))
# ---- series in (theta,u)
SE={}
for k in O[0]['S']:
    kd=O[0]['S'][k][0]; ms=sorted({m for o in O for m,_ in o['S'][k][1]}); SE[k]=(kd,ms,cheb([[dy(dict(o['S'][k][1]).get(m,(0,0))) for m in ms] for o in O]))
kM=UF(15*(x0+D)/(2*PI)); edv=max(o['edv'] for o in O); Lam=0.
geoR=geo(Bx,ct,st,1); RG={k:geoR[k].lohi() for k in ('g','k1','k2','K','mu','h','x2','xn','rho2','nz')}; zmax=Bx['z'].sup(); kk=max(abs(v) for k in ('k1','k2') for v in RG[k]); kp=max(geoR['kp1'].sup(),geoR['kp2'].sup())
sv=lambda k: box(fl_(SE[k][2]),th,ht*1.0001,uu,hu*1.0001,np.array(SE[k][1]),SE[k][0][1]==1); Ub=sv('U'); Ub=I(Ub.c,Ub.r+E['U']); S1b=sv('S1'); Lam=S1b.sup()+E['S1']; Wb=Ub*geoR['mu'].inv(); supW=Wb.sup(); supU=Ub.lohi()[1]; muS=RG['mu'][1]; hmin,hmax=RG['h']; low=min(hmin,1/hmax)*(1-1e-12)
t3=min(((st*st*(geoR['h']*Ub+0.2*(geoR['h']*geoR['mu'])-20*(1-q)*low*geoR['h'])-16*q).lohi()[1],q) for q in (1.,.8,.6,.4,.2)); ok3=t3[0]<-1e-6   # m>=4; m=3 is a matrix block without S
out('for all x of the cell: residual <= %.2e, U %.1e, mu S[s] %.1e; Lam <= %.4f |W| <= %.2f sup U %.2f h in [%.3f,%.3f] k <= %.3f dk/ds <= %.2f min x.nu %.3f; m>=4: %.3f (share %.1f) %s'%(eps0,E['U'],max(E[k] for k in JOB),Lam,supW,supU,hmin,hmax,kk,kp,RG['xn'][0],t3[0],t3[1],ok3))
# ---- Gauss points, volume, sign count
KU=max(max(SE[k][1]) for k in SE); LB=int(opt.get('LB',38)); nG=2*((KU+LB+12)//2); GQ=[arb.legendre_p_root(nG,i,True) for i in range(nG//2)]; TH=[t.acos() for t,_ in GQ]; WT=[2*w for _,w in GQ]; NG=len(TH); sing=[a.sin() for a in TH]; assert 3*K+4<2*nG
CO={}
def tri(k,q):
    if (k,q) not in CO: CO[k,q]=[(a*k).cos() if q==0 else (a*k).sin() for a in TH]
    return CO[k,q]
EV={k:SE[k][2]*arb_mat([tri(m,SE[k][0][1]) for m in SE[k][1]]) for k in SE}   # rows n (Chebyshev in u), columns Gauss points
VA={k:[UF(sum((abs(SE[k][2][n,j]) for j in range(len(SE[k][1]))),arb(0)))*n*n for n in range(N+1)] for k in SE}   # |F(u)-F(uc)| <= hw sum_n VA[n]
bG,zG=[BA[k]*arb_mat([tri(m,0) for m in range(K+1)]) for k in ('b','z1')]; nV=3*N; Vv=[]
for i in range(nV+1): Ti=arb_mat([[(PI*i*n/nV).cos() for n in range(N+1)]]); bb,zz_=Ti*bG,Ti*zG; Vv.append(PI*sum((WT[a]*sing[a]**2*bb[0,a]**2*zz_[0,a] for a in range(NG)),arb(0))-4*PI/3)
dV=UF(sum((abs(sum((Vv[i]*(PI*i*n/nV).cos()*(arb(1)/2 if i in (0,nV) else 1) for i in range(nV+1)),arb(0)))*2/nV for n in range(nV+1)),arb(0)))
def tvec(H,M_,q):   # floating point trial vector orthogonal to q
    n=len(q); i=int(np.argmax(abs(q))); Z=np.array([[1. if a==b else 0. for a in range(n)] for b in range(n) if b!=i]).T; Z[i]=[-q[b]/q[i] for b in range(n) if b!=i]; w,v=np.linalg.eig(np.linalg.solve(Z.T@M_@Z,Z.T@H@Z)); z=Z@v[:,np.argmin(w.real)].real; return z/math.sqrt(z@M_@z)
def gram(a,b_): return arb_mat([[x*w for x,w in zip(r,WT)] for r in a])*arb_mat(b_).transpose()
def spd(Q_):
    n=Q_.nrows(); Q_=[[Q_[i,j] for j in range(n)] for i in range(n)]
    for k in range(n):
        if not Q_[k][k]>0: return False
        for i in range(k+1,n):
            l=Q_[i][k]/Q_[k][k]
            for j_ in range(k+1,i+1): Q_[i][j_]=Q_[i][j_]-l*Q_[j_][k]; Q_[j_][i]=Q_[i][j_]
    return True
xe=f(x0+D); CM={(0,0):2.2,(0,1):1.1,(1,0):1.1,(1,1):1.1,(2,0):min(1.1,6.5*(1-xe)),(2,1):min(.8,4.5*(1-xe)),(3,0):min(.15,2.5*(1-xe)),(3,1):min(.15,2.5*(1-xe))}; WANT={(0,0):1,(0,1):1,(1,0):1,(1,1):1,(2,0):0,(2,1):0,(3,0):0,(3,1):0}; BL={}
for (m,p) in CM:
    ls=list(range(m+p,LB+1,2)); yy=[ylm(m,LB+1,t) for t,_ in GQ]; Y=[[yy[i][l-m]*sing[i]**m for i in range(NG)] for l in ls]; dY=[[((l+1)*GQ[i][0]*yy[i][l-m]-yy[i][l+1-m]*(arb(2*l+1)/(2*l+3)*((l+1)**2-m*m)).sqrt())*sing[i]**m for i in range(NG)] for l in ls]; dn=[k for k in JOB if k[:2]==(m,p)]; sg_=[[yy[i][k[2]-m]*sing[i]**m for i in range(NG)] for k in dn]; BL[m,p]=(ls,Y,dY,dn,sg_)
Ns=int(opt.get('Ns',240)); hw=1/Ns; okI=True; worst={}; tau=None; ALO=9e9; AHI=0.; tab=[]; nmat=lambda Q_: np.array([[f(Q_[i,j]) for j in range(Q_.ncols())] for i in range(Q_.nrows())]); r2_=arb(2).sqrt()
for e in range(Ns):
    uc=(arb(2*e+1)/Ns-1).mid(); Tu=[(n*uc.acos()).cos() for n in range(N+1)]; Tm=arb_mat([Tu]); at=lambda k: (lambda R: [R[0,i] for i in range(NG)])(Tm*EV[k]); va=lambda k: UF(arb(hw)*sum(VA[k])*arb('1.000001')); Ug,mg,hg,h1g,ehg,eng=[at(k) for k in ('U','mu','h','h1','eh','en')]; vU,vm,vh=va('U'),va('mu'),va('h'); xc=x0+D*uc; kl=15*(xc-D*hw)/(2*PI); kc=15*xc/(2*PI); rh_=UF((arb(vh)+2*E['h'])/arb(low)); assert rh_<.5
    for (m,p),cm in CM.items():
        c_=arb(cm); ls,Y,dY,dn,sg_=BL[m,p]; n=len(ls); Uc=[a_+c_*b_ for a_,b_ in zip(Ug,mg)]; Fv=[[hg[i]*(l*(l+1))*y[i]-h1g[i]*d_[i]+m*m*ehg[i]*y[i]-Uc[i]*y[i] for i in range(NG)] for l,y,d_ in zip(ls,Y,dY)]; eD=2*n*((arb(E['h'])+2*arb(E['h1']))*ls[-1]*(ls[-1]+1)+arb(E['eh'])*m*m)
        if m==3: SL=arb(0); A=gram(Fv,Y)   # S>=0 dropped
        else:
            psi=[at(k) for k in dn]; ep=arb(max(E[k]+va(k) for k in dn)); MS=gram(sg_,psi); MS=(MS+MS.transpose())*(arb(1)/2); assert spd(MS); Mi=MS.inv(); Gm=gram(psi,Y); Cc=Mi*Gm; nz_=Mi*gram(psi,psi)*Mi.transpose(); zz1=sum((U(nz_[i,i]).sqrt() for i in range(len(dn))),arb(0)); kS=kl*0 if 'noS' in opt else kl; SL=arb(kM)*r2_*ep*(2*zz1+zz1*zz1); A=gram(Fv,Y)+(Gm.transpose()*Cc)*kS; Fv=arb_mat(Fv)+(Cc.transpose()*arb_mat(psi))*kS; Fv=[[Fv[i,q] for q in range(NG)] for i in range(n)]
        e1=U((E['U']+vU+c_*(arb(E['mu'])+vm)+eD+SL+arb(rh_)*(arb(supU)+c_*muS))/(1-arb(rh_))); FY=gram(Fv,Y); T2=gram(Fv,Fv)-FY*FY.transpose(); L1=ls[-1]+2; beta=L(arb(low)*L1*(L1+1)-supU-c_*muS-e1); assert beta>0
        Q_=A-T2*(1/beta); Q_=arb_mat([[(Q_[i,j_]+Q_[j_,i])/2+(-e1 if i==j_ else 0) for j_ in range(n)] for i in range(n)]); w_,vv=np.linalg.eigh(nmat(Q_)); ne=int((w_<=0).sum())
        if ne: H=arb_mat([[arb(float(vv[i,j_])) for j_ in range(ne)] for i in range(n)]); Q_=Q_+(H*H.transpose())*77
        ok=spd(Q_) and ne<=WANT[m,p]; okI=okI and ok; r_=(ok,round(float(w_[ne]),3),ne,round(f(e1),3)); worst[m,p]=min(worst.get((m,p),r_),r_)
        if (m,p)==(0,0):
            li=[k[2] for k in dn]; ds=[dY[ls.index(l)] for l in li]; H=gram([[hg[i]*d_[i]/sing[i]**2 for i in range(NG)] for d_ in ds],ds)-gram([[a_*b_ for a_,b_ in zip(s_,Ug)] for s_ in sg_],sg_)+MS*kc; MM=gram([[a_*b_ for a_,b_ in zip(s_,mg)] for s_ in sg_],sg_); me=gram([mg],sg_); ze=[arb(float(q)) for q in tvec(nmat(H),nmat(MM),nmat(me)[0])]; ze[0]-=(sum((me[0,i]*ze[i] for i in range(len(ze))),arb(0))/me[0,0]).mid()
            zv=arb_mat([[q] for q in ze]); n1=sum((abs(q) for q in ze),arb(0)); n2=sum((q*q for q in ze),arb(0)); rest=U(abs((me*zv)[0,0])+(arb(E['mu'])+vm)*(2*n2).sqrt()); sS=abs((zv.transpose()*MS*zv)[0,0]); qz=(zv.transpose()*H*zv)[0,0]+(arb(E['U'])+vU+(arb(E['h'])+vh)*li[-1]*(li[-1]+1))*n2+arb(kM)*r2_*n1**2*ep+15*D*hw/(2*PI)*sS; mz=(zv.transpose()*MM*zv)[0,0]; mhi=U(mz+(arb(E['mu'])+vm)*n2)
            ar_=2*PI*sum((WT[i]*mg[i] for i in range(NG)),arb(0)); da=4*PI*(arb(E['mu'])+vm); alo,ahi=L(ar_-da),U(ar_+da); ALO=min(ALO,f(alo)*(1-1e-12)); AHI=max(AHI,f(ahi)*(1+1e-12)); w1_=arb(supW)+arb(kM)*Lam; cons=rest*2*PI/alo; mm=f(L(-(qz+(2*w1_*mhi.sqrt()*cons+w1_*cons**2)*10)/mhi))*(1-1e-12); tau=mm if tau is None else min(tau,mm)
    tab.append((f(xc),f((ar_+kc*2*PI*sum((WT[i]*eng[i] for i in range(NG)),arb(0)))/(4*PI)-1-2*xc)))
out('sign count at %d sub-intervals: %s; worst (ok, lowest eigenvalue above c after losses, dimension, loss): %s; trial <= -%.4f'%(Ns,okI,worst,tau))
# ---- Newton-Kantorovich, formulas of the text with 5 to 10 per cent more room (as prog2b.py)
A_=lambda v: arb(v); kk,kp,Lam,supW,eps0,dV,kap,muS,edv=[A_(v) for v in (kk,kp,Lam,supW,eps0,dV,kM,muS,edv)]; w1=U(supW+2*kk*eps0+kap*Lam); cg=A_(min(tau,CM[0,0]))-2*kk*eps0; assert bool(cg>0) and RG['xn'][0]>0 and RG['x2'][0]>0; C0=U(1/cg); ar=A_(ALO).sqrt(); aru=A_(AHI).sqrt(); om=arb(12); big=lambda *a: max(a,key=f)
a1=U(big(C0,(C0*w1+1)/ar/om)); a7=(w1*a1+1)/ar; a3=1+w1*a1; a2=(a1*a3).sqrt(); Kn=A_(max(0.,-RG['K'][0])); a4=(a3**2+Kn*a2**2).sqrt(); a6=(a4*(a4**2+(kk*a2)**2).sqrt()/PI).sqrt(); Lh=A_(RG['g'][1])*PI/2; a5=a1/ar+a6*Lh; ca=PI/2*A_(RG['x2'][1])/A_(RG['xn'][0])/A_(RG['x2'][0]).sqrt(); gv=arb('12.8'); lamM=U(sum((abs(lamc[n,0]) for n in range(N+1)),arb(0)))
def theta(r):
    e5,e6=a5*r,a6*r; assert kk*e5<0.01 and e6<0.01 and e5<0.01; Li=ca*(e6+kk*e5); assert Li<0.05; il=Li/(1-Li); q=kk*e5
    t=5*kk**2*e6**2*a1+((2.2*kk*a3+2.7*kp*a2+9*kk**2*e5*a2+9*kk**2*e6*a2)*r+9*kk*e6**2*a4*r)*a5+(2.4*q+1.8*e6**2)*a3+(3.5*kp*a1+4.4*kk*a2+3.5*e6*a4)*r*a6
    t+=kap*a1*(2.2*kk*q*2*PI+2.2*kk*(gv+1.2*Lam)*e5+2.2*q*gv+Lam*(3.4*(q+e6)+1.2*il)+Lam*(4.8*q+1.3*il)); t+=(lamM+a7*r)*2.2*kk*q*a1+2.2*kk*a7*r*a1+2.2*q*a7*aru+om*2.2*q*a1*aru; return U(t)
r0=U(eps0*aru+om*dV); r=U(2*r0)
try: th_=theta(r); okN=bool(r0+th_*r<r and th_<1)
except AssertionError: th_=arb(9); okN=False
R_=1e-3
while R_>1e-14:
    try:
        if bool(theta(arb(R_))<0.9 and r0<0.1*R_): break
    except AssertionError: pass
    R_/=1.4
beq=Bx['b']; b0lo=float((beq.c-beq.r)[:,0].min()); mr=A_(RG['rho2'][1])/A_(b0lo)**2; dl=kk*a5*r+a6*r; Li=ca*dl; il=Li/(1-Li); dH=a7*r+kap*(gv+1.2*Lam)*a5*r+eps0; d2=arb('1.1')*(mr-arb('0.5'))*dH+6*mr*kp*Lh*dl; d1=dH+d2; loss=U(2.2*kk*(d1+d2)+(d1+d2)**2+kap*(2.2*dl*gv+Lam*(3.4*dl+1.2*il))+14*dl*w1+kap*Lam*(3.5*il+11*dl)+12*dl); okT=bool(loss<0.1 and tau>3*loss and loss<min(CM.values())/2)
out('NK: C0 %.3f volume defect %.1e |F(0)| %.2e r %.2e theta %.2e -> %s; contraction up to r=%.2e; rho ratio^2 %.4f; index transfer loss %.1e -> %s'%(f(C0),f(dV),f(r0),f(r),f(th_),okN,R_,f(mr),f(loss),okT)); dE=U((2*r0+4*(a3+w1*a1+a7*ar+1)*r)*a1*r+lamM*dV); Bt=[]
for h_ in range(60,100):
    xq=arb(h_)/100; uq=(xq-x0)/D
    if not (uq>=-1 and uq<=1): continue
    Tq=[arb(1),uq]
    for n in range(1,N): Tq.append(2*uq*Tq[-1]-Tq[-2])
    R=[arb_mat([Tq])*EV[k] for k in ('mu','en')]; I2=[2*PI*(sum((WT[i]*v[0,i] for i in range(NG)),arb(0))+arb(0,2*E[k])) for v,k in zip(R,('mu','en'))]; Bq=(I2[0]+15*xq/(2*PI)*I2[1]+arb(0,dE))/(4*PI)-1-2*xq; Bt.append('%.2f: %s'%(h_/100,Bq.str(12)))
out('energy of the saddle above the ball, enclosures: '+'; '.join(Bt),'memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
if not (okI and ok3 and okN and okT): print('NOT PROVED: sign count %s, m>=4 %s, contraction %s, index transfer %s'%(okI,ok3,okN,okT))
print('RESULT2 cell %s [%.8f, %.8f] %s GLUE'%(c['id'],f(x0-D),f(x0+D),'OK' if okI and ok3 and okN and okT else 'FAIL'),json.dumps(dict(ends=[names[N],names[0]],alpha=[f(a) for a in (a1,a2,a3,a4,a5,a6,a7)],r=f(r),R=R_)),flush=True)
