# (1) columns of the matrix M against 120-bit arithmetic with 34 Gauss nodes; (2) half sodium conductance (its own pulse, floating point); (3) all eigenvalues near the line from a matrix pencil (floating point)
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
from cert_count import *; import mpmath, warnings; warnings.filterwarnings('ignore')
from flint import acb,arb,ctx
def load(name,grid):
    f=np.load(D+'/data/%s.npz'%name); c=Col(f['x'],int(f['p'])); X=c.ev(f['X'],grid); gna=float(f['gna']); phi=float(f['phi']); co=coef(X[0],X[2:],phi,gna); r=rest(gna); return BS(grid,co,coef(r[0],r[2:],phi,gna),float(f['K'])),X
def grid(x0,x1,x2,xN,h,gr=1.08,hm=.25):
    r=list(np.linspace(x0,x1,int(round((x1-x0)/h))+1)); s=h
    while r[-1]<xN: s=min(s*gr,hm); r.append(r[-1]+s)
    l=[]; s=h; t=x0
    while t>x2: s=min(s*gr,hm); t-=s; l.append(t)
    return np.array(l[::-1]+r)
def column(b,lam,j,nq=34):
    ctx.prec=120; mpmath.mp.prec=140; xs,ws=np.polynomial.legendre.leggauss(nq); X=[];W=[]
    for x0 in xs:
        x=mpmath.mpf(float(x0)); 
        for _ in range(4): p,p1=mpmath.legendre(nq,x),mpmath.legendre(nq-1,x); dp=nq*(x*p-p1)/(x*x-1); x-=p/dp
        p1=mpmath.legendre(nq-1,x); dp=nq*(x*0-p1)/(x*x-1); X.append(arb(mpmath.nstr((x+1)/2,40)));W.append(arb(mpmath.nstr(1/((1-x*x)*dp*dp),40)))
    A=arb; l=acb(lam.real,lam.imag); K=A(b.K); a=K/2; c=A(b.c); k=(K*(K/4+l+c)).sqrt(); q=K/(2*k); n=b.n; om=[acb(0)]*3; R=[];L=[]
    for m in range(n-1):
        h=A(float(b.x[m+1]))-A(float(b.x[m])); f=lambda v,y:A(float(v[m]))+(A(float(v[m+1]))-A(float(v[m])))*y/h; ph=(lambda y:y/h) if m==j-1 else (lambda y:1-y/h) if m==j else None
        def w(i,y):
            g0=A(float(b.ga[i][m])); sl=(A(float(b.ga[i][m+1]))-g0)/h; r=om[i]*(-(l+a+g0)*y-sl*y*y/2).exp()
            if ph:
                for u,v in zip(X,W): t=y*u; r+=v*y*(-(l+a+g0)*(y-t)-sl*(y*y-t*t)/2).exp()*f(b.F[i],t)*ph(t)
            return r
        r1=l1=acb(0)
        if ph or any(abs(complex(o.mid()))>1e-30 for o in om):
            for u,v in zip(X,W):
                y=h*u; s=sum((f(b.G[i],y)*w(i,y) for i in range(3)),acb(0)); s=s+(f(b.g,y)-c)*ph(y) if ph else s; r1+=v*h*(-k*(h-y)).exp()*s; l1+=v*h*(-k*y).exp()*s
        om=[w(i,h) for i in range(3)]; R.append(r1);L.append(l1)
    r=acb(0); out=[r]
    for m in range(n-1): r=r*(-k*(A(float(b.x[m+1]))-A(float(b.x[m])))).exp()+R[m]; out.append(r)
    fl=sum((A(float(b.r[1][i]))*om[i]/(k+l+a+A(float(b.r[2][i]))) for i in range(3)),acb(0)); out[n-1]+=fl
    for m in range(n-2,-1,-1): fl=fl*(-k*(A(float(b.x[m+1]))-A(float(b.x[m])))).exp()+L[m]; out[m]+=fl
    return np.array([complex((q*o).mid()) for o in out])
if __name__=='__main__':
    mode=sys.argv[1]; w=0.
    if mode=='entries': b,_=loadcert()
    for lam in () if mode!='entries' else (CFG['lam']+.045j,-.2+45j,10+30j):
        M=b.M(lam); w=max([w]+[np.abs(M[:,j]-column(b,lam,j)).max() for j in (150,450,880)])
    if mode=='entries': print('ENTRIES: largest difference of nine columns of M to 120-bit values %.1e'%w)
    if mode=='half':
        g=grid(-.6,3.4,-3.5,16.,.012,1.05,.2); bb,X=load('half',g); c=Cert(g,(bb.g,bb.G,bb.ga,bb.F),bb.r,bb.K); z=np.zeros(10); c.setup(np.zeros((c.n-1,10)),z,z,0.); print('FLOATING, half sodium conductance, K %.6f, line Re=-0.1:'%c.K); count(c,-.1,loose=True)
    if mode!='pencil': sys.exit()
    f=np.load(D+'/data/%s.npz'%PULSE); c=Col(f['x'],int(f['p'])); S=[]
    for sg,l,rad in c.eigen(f['X'],float(f['K']),PH,120.,[-.2,.5,1j,2j,4j,3,7,-.3+7j],8): S+=[u for u in l if u.imag>-1e-6 and abs(u-sg)<rad*1.0001 and u.real>-.45]
    U=[]
    for u in sorted(S,key=lambda u:-u.real):
        if all(abs(u-v)>1e-4 for v in U): U.append(u)
    print('FLOATING, matrix pencil: eigenvalues with Re>=-0.45 in the discs searched:',np.round(U,5),'peak %.0f MB'%peak())
