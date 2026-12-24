"""Test of the rounding argument of program 2 for products on the grid, with its own functions (prog2b.functional, Dual): add an artificial error e on the grid, compare the change of the dual norm with the bound EA*sqrt(c), and check the exactness of the grid for |v|^2."""
import sys,os,math,numpy as np;E=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,E+'/../two');import prog2b as P,prog2
R,F=prog2.read(E+'/../../data/fold.npz');u,_=prog2.cutfield(F,3,4,9);L,N,J=2*3,2*4,2*u.dims()[2];jt=J+6;M=2*(jt+4);Yt=prog2.Y(jt,M);nx,nz=2*L+1,2*N+1;w=Yt.w[None,None,:]/(nx*nz);rng=np.random.default_rng(5);X,Z=P.trig(L,nx,nx),P.trig(N,nz,nz)
# all test functions up to (L,N,jt): random v, its values on the grid by comps(), its exact L2 norm by gramq(s=1) with more points
V=np.zeros((3,nx,nz,M+1));l2=0.;en=0.;keys=[];Yb=prog2.Y(jt,M+20);one=np.ones(M+21);worst=0.;c=0.
for l in range(L+1):
    for n in range(N+1):
        for kind in 'PT':
            for e in (0,1):
                js=prog2.jl(kind,l,n,e,jt)
                if not len(js): continue
                x=rng.normal(size=len(js))/js**2;G=prog2.gramq(kind,js,l,n,Yb);G0=prog2.gramq(kind,js,l,n,Yb,False,one);l2+=x@G0@x;en+=x@G@x;W=np.linalg.inv(np.linalg.cholesky(G));c=max(c,np.linalg.norm(W@G0@W.T,2));keys.append((kind,l,n,e,js,W))
                for i,q in enumerate(prog2.comps(kind,l,n,e)):
                    if q is not None: d,fa,tx,tz=q;V[i]+=fa*np.einsum('a,b,y->aby',X[tx][:,l],Z[tz][:,n],x@Yt.f[('p' if kind=='P' else 't')+str(d)][js])
disc=(V**2*w).sum();print('L2 norm^2 of a random test field: on the grid %.15g exact %.15g'%(disc,l2));ok=abs(disc-l2)<1e-12*l2
for name,E in (('random signs',rng.choice([-1.,1.],size=(3,nx,nz,M+1))),('aligned with the field',V/np.sqrt((V**2).sum(0).max()))):
    nE=math.sqrt((E**2*w).sum());s=0.
    for kind,l,n,e,js,W in keys:
        g=np.zeros(len(js))
        for i,q in enumerate(prog2.comps(kind,l,n,e)):
            if q is not None: d,fa,tx,tz=q;g+=fa*Yt.f[('p' if kind=='P' else 't')+str(d)][js]@(np.einsum('a,b,aby->y',X[tx][:,l],Z[tz][:,n],E[i])/(nx*nz)*Yt.w)
        s+=((W@g)**2).sum()
    b=nE*math.sqrt(c);print('error field %-24s dual norm %.6e bound ||e|| sqrt(c) %.6e ratio %.3f'%(name,math.sqrt(s),b,math.sqrt(s)/b));ok&=math.sqrt(s)<=b*(1+1e-9)
print('c = %.6f, 4/pi^2 = %.6f'%(c,4/math.pi**2));ok&=c<=4/math.pi**2*(1+1e-9)
print('RESULT rounding','OK' if ok else 'FAIL')
