"""Second program: stream function, resistivity tensor, bilinear elements on a mesh graded towards the pad ends.
The rim rule is NOT built into this discretisation (it is exact only in the limit of a fine mesh), so agreement is a real test.
J = (psi_y, -psi_x), E = rho J, curl E = 0; psi is constant on every free stretch of the rim; the potential steps along
the rim are the residuals of the rim equations.  Contacts 1 left, 2 bottom, 3 right, 4 top (counterclockwise)."""
import numpy as np, resource, sys, time
import scipy.sparse as sp, scipy.sparse.linalg as sl
T0=time.time()
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>280: print('STOP memory',m); sys.exit(1)
    return m
def line(B,m,p=2.):
    t=np.linspace(0,1,m+1); g=t**p/(t**p+(1-t)**p); return np.concatenate([a+(b-a)*g[:-1] for a,b in zip(B[:-1],B[1:])]+[[B[-1]]])
S=np.array([[1.,-1],[-1,1]]); M=np.array([[2.,1],[1,2]])/6; D=np.array([[-1.,-1],[1,1]])/2
LX=np.array([0,1,1,0]); LY=np.array([0,0,1,1])
class Film:
    def __init__(s,w,m,extra=()):
        s.w=w; B=np.unique(np.round(np.r_[0,.25,.5,.75,1,.5-w/2,.5+w/2,list(extra)],12)); s.x=s.y=line(B,m); n=s.n=len(s.x)-1
        i,j=np.meshgrid(np.arange(n),np.arange(n),indexing='ij'); i,j=i.ravel(),j.ravel(); s.hx,s.hy=np.diff(s.x)[i],np.diff(s.y)[j]
        s.cx,s.cy=s.x[i]+s.hx/2,s.y[j]+s.hy/2; s.T=(i[:,None]+LX)*(n+1)+j[:,None]+LY; q=np.arange((n+1)**2).reshape(n+1,n+1)
        s.rim=np.r_[q[:-1,0],q[-1,:-1],q[:0:-1,-1],q[0,:0:-1]]; X,Y=s.x[s.rim//(n+1)],s.y[s.rim%(n+1)]
        a,b=.5-w/2,.5+w/2; e=1e-9; In=lambda z:(z>a+e)&(z<b-e); s.pad=[(X==0)&In(Y),(Y==0)&In(X),(X==1)&In(Y),(Y==1)&In(X)]
        s.pos=np.where(Y==0,X,np.where(X==1,1+Y,np.where(Y==1,3-X,4-Y))); s.n2=(n+1)**2
    def patch(s,P): k=len(P); return P[np.minimum((s.cx*k).astype(int),k-1),np.minimum((s.cy*k).astype(int),k-1)]
    def states(s,sx,sy,a):
        sx,sy,a=[np.broadcast_to(z,s.cx.shape) for z in (sx,sy,a)]; d=sx*sy+a*a; rxx,ryy,rxy=sy/d,sx/d,-a/d; r=s.hy/s.hx
        ii,jj=np.meshgrid(range(4),range(4),indexing='ij'); f=lambda A,B:(A[LX[ii],LX[jj]]*B[LY[ii],LY[jj]])
        XX,YY,XY=f(S,M),f(M,S),f(D,D.T); K=(ryy*r)[:,None,None]*XX+(rxx/r)[:,None,None]*YY+(rxy)[:,None,None]*(XY-XY.T)
        K=sp.csr_matrix((K.ravel(),(np.repeat(s.T,4,1).ravel(),np.tile(s.T,4).ravel())),(s.n2,s.n2))
        free=np.ones(s.n2,bool); free[s.rim[~(s.pad[0]|s.pad[1]|s.pad[2]|s.pad[3])]]=False; F=np.flatnonzero(free); G=np.flatnonzero(~free)
        lu=sl.splu(K[F][:,F].tocsc()); out=[]; c=[3.5,.5,1.5,2.5]
        for p,q in ((3.5,1.5),(.5,2.5)):   # current in at p, out at q: psi 0 from p to q counterclockwise, 1 from q to p
            psi=np.zeros(s.n2); t=s.pos; psi[s.rim]=((t>q)|(t<p)) if p<q else ((t>q)&(t<p)); psi[F]=0
            psi[F]=lu.solve(-K[F][:,G]@psi[G]); du=(K@psi)[s.rim]; u=np.cumsum(du); out.append((u-u.mean(),abs(du.sum())))
        return out[0][0],out[1][0]
    def mid(s,u,k): i=np.flatnonzero(s.pad[k]); return u[i[0]]       # potential of the pad (constant on it)
    def reading(s,u,v): return ((s.mid(u,1)-s.mid(u,3))-(s.mid(v,0)-s.mid(v,2)))/2
def area(x,y): return .5*np.sum(x*np.roll(y,-1)-np.roll(x,-1)*y)
def crossings(x,y):
    P=x+1j*y; Q=np.roll(P,-1); ok=abs(Q-P)>1e-9*abs(P).max(); P,Q=P[ok],Q[ok]; n=len(P); cr=lambda a,b:(a.conjugate()*b).imag
    A=cr((Q-P)[:,None],P[None]-P[:,None])*cr((Q-P)[:,None],Q[None]-P[:,None]); C=(A<0)&(A.T<0); return int(np.triu(C,2).sum())
if __name__=='__main__':
    rng=np.random.default_rng(11); lg=lambda c:c**rng.random((4,4)); worst=0; ncross=0
    print('T1 reading / (sigma_xy x area) - 1, per cent, pads 1/8, meshes m = 9, 18, 36 cells per piece')
    for c,a in ((1,.5),(10,1e-3),(10,.5),(100,.5),(100,3.),(30,30.)):
        P,Q=lg(c),lg(c); r=[]
        for m in (9,18,36):
            f=Film(.125,m); u,v=f.states(f.patch(P),f.patch(Q),a); A=area(u,v); r.append(100*(f.reading(u,v)/(a*A)-1)); ncross+=crossings(u,v)
        worst=max(worst,abs(r[-1])); print(f'  contrast {c:3d}, sigma_xy {a:6.3f}: '+' '.join(f'{z:+.3f}' for z in r)+f'   area {A:.5g}')
    f=Film(.5,12); R=[]
    for t in range(12):
        P,Q=lg(20),lg(20); W=.2+.8*rng.random((4,4)); u,v=f.states(f.patch(P),f.patch(Q),f.patch(W)); R.append((f.reading(u,v)/area(u,v)-W.min())/(W.max()-W.min())); ncross+=crossings(u,v)
    print(f'T2 sigma_xy uneven (.2 to 1), sigma_xx contrast 20, 12 films: place between smallest (0) and largest (1): {min(R):.3f} to {max(R):.3f}')
    print('T3 square hole of side h in the middle, its edge not read: reading/truth',end=' ')
    for h in (.1,.2,.4):
        f=Film(.125,10,(.5-h/2,.5+h/2)); H=(abs(f.cx-.5)<h/2)&(abs(f.cy-.5)<h/2); u,v=f.states(np.where(H,1e-7,1),np.where(H,1e-7,1),np.where(H,0,.1)); print(f'h={h}: {f.reading(u,v)/(.1*area(u,v)):.3f}',end='; ')
    print(f'\nT4 self-crossings of the closed curve in all films above: {ncross}')
    f=Film(.125,24); P=lg(10); W=np.ones((4,4)); W[1,2]=1.05; u,v=f.states(f.patch(P),f.patch(P),.5*f.patch(W)); e1=f.reading(u,v)/(.5*area(u,v))-1
    u,v=f.states(f.patch(P),f.patch(P),.5); e2=(f.mid(u,1)-f.mid(u,3))/(.5*area(u,v))-1
    print(f'C1 control, sigma_xy 5 per cent larger in one patch of sixteen: {100*e1:+.3f} per cent; C2 control, V24 without the exchange: {100*e2:+.1f} per cent')
    bad=(worst>.05)+(min(R)<0)+(max(R)>1)+(ncross>0)+(abs(100*e1)<4*worst)+(abs(100*e2)<4*worst)
    print('worst on the finest mesh, per cent',round(worst,4),'|','PASSED' if bad==0 else f'FAILED {bad}','| peak MB',round(peak()),'s',round(time.time()-T0)); sys.exit(bool(bad))
