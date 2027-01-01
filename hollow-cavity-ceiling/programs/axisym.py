"""Cavities of revolution, lowest mode with H around the axis. Quadratic elements for psi = r H: -div(grad psi/r) = k^2 psi/r, free on metal, 0 on the axis and on a magnetic wall.
rho = largest x.n on the wall, ball = largest |x|, origin as stated; share = G/(Z0 k rho/2)."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, resource
from scipy.optimize import brentq,fsolve
bad=[]
def need(ok,what):
    if not ok: bad.append(what); print('FAILED:',what)
def end():
    print('all tests of this program passed' if not bad else 'TESTS FAILED: %d'%len(bad)); raise SystemExit(bool(bad))
Z0=376.730313668; g,gw=np.polynomial.legendre.leggauss(4); N1=lambda t:np.array([t*(t-1)/2,1-t*t,t*(t+1)/2]); D1=lambda t:np.array([t-.5,-2*t,t+.5])
def solve(X,Y,mask,k0,skip,mag=None):
    nx,ny=mask.shape; idx=np.arange(X.size).reshape(X.shape); el=np.argwhere(mask); I=np.stack([idx[2*el[:,0]+a,2*el[:,1]+b] for a in range(3) for b in range(3)],1); x,y=X.ravel(),Y.ravel(); K=np.zeros((len(el),9,9)); M=K.copy()
    for p in range(4):
        for q in range(4):
            n=np.outer(N1(g[p]),N1(g[q])).ravel(); a=np.outer(D1(g[p]),N1(g[q])).ravel(); b=np.outer(N1(g[p]),D1(g[q])).ravel(); xa,xb,ya,yb=x[I]@a,x[I]@b,y[I]@a,y[I]@b; J=xa*yb-xb*ya
            gx=(a[None]*yb[:,None]-b[None]*ya[:,None])/J[:,None]; gy=(b[None]*xa[:,None]-a[None]*xb[:,None])/J[:,None]; c=gw[p]*gw[q]*abs(J)/(x[I]@n); K+=c[:,None,None]*(gx[:,:,None]*gx[:,None,:]+gy[:,:,None]*gy[:,None,:]); M+=c[:,None,None]*np.outer(n,n)[None]
    r=np.repeat(I,9,1).ravel(); c=np.tile(I,(1,9)).ravel(); n=X.size; K=sp.csc_matrix((K.ravel(),(r,c)),(n,n)); M=sp.csc_matrix((M.ravel(),(r,c)),(n,n)); use=np.zeros(n,bool); use[I.ravel()]=True; use&=x>1e-9
    if mag is not None: use&=~mag(x,y)
    f=np.flatnonzero(use); lam,V=sl.eigsh(K[f][:,f],1,M[f][:,f],sigma=k0*k0,v0=np.random.default_rng(0).normal(size=len(f))); P=np.pad(mask,1); ed=[]
    for i,j in el:
        a,b=2*i,2*j
        for dead,e in ((P[i,j+1],((0,0),(0,1),(0,2))),(P[i+2,j+1],((2,0),(2,1),(2,2))),(P[i+1,j],((0,0),(1,0),(2,0))),(P[i+1,j+2],((0,2),(1,2),(2,2)))):
            if not dead: ed.append([idx[a+s,b+t] for s,t in e]+[idx[a+1,b+1]])
    ed=np.array(ed); m=ed[:,1]; ed=ed[(x[m]>1e-9)&~skip(x[m],y[m])]; k=np.sqrt(lam[0]); u=np.zeros(n); u[f]=V[:,0]; W=u@(M@u); H=E=iH=iE=rho=ball=0.
    for t,wt in zip(g,gw):
        A,B=N1(t),D1(t); px,py,tx,ty=x[ed[:,:3]]@A,y[ed[:,:3]]@A,x[ed[:,:3]]@B,y[ed[:,:3]]@B; d=np.hypot(tx,ty); nx_,ny_=ty/d,-tx/d; xn=(px*nx_+py*ny_)*np.sign(nx_*(px-x[ed[:,3]])+ny_*(py-y[ed[:,3]])); c=wt*d/px; h2=(u[ed[:,:3]]@A)**2; e2=((u[ed[:,:3]]@B)/d/k)**2
        H+=(c*h2).sum(); E+=(c*e2).sum(); iH+=(c*xn*h2).sum(); iE+=(c*xn*e2).sum(); rho=max(rho,xn.max()); low=xn.min() if t==g[0] else min(low,xn.min())
    return dict(k=k,G=Z0*k*W/H,y=W/H,e=E/H,id=(iH-iE)/2/W-1,bad=(iH+iE)/2/W-1,rho=rho,low=low,ball=np.hypot(x[ed[:,:3]],y[ed[:,:3]]).max())
def rep(nm,s,R=None,extra=''): R=R or s['rho']; print('%-44s k %.5f G %.2f ohm  rho %.3f ball %.3f min x.n %.3f share %.4f (ball %.4f) e2/b2 on wall %.3f identity error %.0e control %.2f %s'%(nm,s['k'],s['G'],s['rho'],s['ball'],s['low'],2*s['y']/R,2*s['y']/s['ball'],s['e'],s['id'],s['bad'],extra),flush=True); need(abs(s['id'])<(2e-3 if s['low']>0 else .03) and abs(s['bad'])>.3,nm+': identity and control'); need(2*s['y']<s['rho'],nm+': share below 1')
no=lambda x,y:x<-1
def polar(rad,top,n,k0,z0=0.): s=np.linspace(0,1,2*n+1); t=np.linspace(0,top,4*n+1); S,T=np.meshgrid(s,t,indexing='ij'); R=rad(T); return solve(S*R*np.sin(T),S*R*np.cos(T)-z0,np.ones((n,2*n),bool),k0,no)
s=polar(lambda t:1+0*t,np.pi,12,2.5); rep('sphere TM011 (exact share .73432)',s); need(abs(2*s['y']-.73432)<1e-4,'sphere')
# accelerating cell: equator 103.3, iris 35, half length 57.692, arcs 42/42 and 12/19 mm (middle cell of the TESLA shape)
Lh,Re,Ri,A,B,a,b=57.692,103.3,35.,42.,42.,12.,19.
def F(v): p,q=v; x1,y1=A*np.sin(p),Re-B+B*np.cos(p); x2,y2=Lh-a*np.sin(q),Ri+b-b*np.cos(q); return [(y2-y1)+B/A*np.tan(p)*(x2-x1),B/A*np.tan(p)-b/a*np.tan(q)]
p,q=fsolve(F,[1.2,1.2]); x1,y1=A*np.sin(p),Re-B+B*np.cos(p); x2,y2=Lh-a*np.sin(q),Ri+b-b*np.cos(q)
pr=lambda z:np.where(z<x1,Re-B+B*np.sqrt(np.maximum(0,1-(z/A)**2)),np.where(z<x2,y1+(y2-y1)*(z-x1)/(x2-x1),np.where(z<Lh,Ri+b-b*np.sqrt(np.maximum(0,1-((Lh-z)/a)**2)),Ri)))
def cell(pipe,nev=10):
    z=np.concatenate([A*np.sin(np.linspace(0,p,17)),np.linspace(x1,x2,9)[1:],(Lh-a*np.sin(np.linspace(q,0,13)))[1:]]+([np.linspace(Lh,Lh+pipe,13)[1:]] if pipe else [])); S,Z=np.meshgrid(np.linspace(0,1,2*nev+1),z,indexing='ij')
    return solve(S*pr(Z),Z,np.ones((nev,(len(z)-1)//2),bool),.0272,lambda x,y:(y<1e-6)|((y>Lh-1e-6) if not pipe else no(x,y)),(lambda x,y:y>Lh-1e-6) if not pipe else None)
s=cell(42.308); rep('cell, pipes closed at 100 mm from the centre',s,extra='f %.4f GHz'%(s['k']*299.792458/2/np.pi))
s=cell(0); print('cell of a long chain, pi mode (magnetic wall in the iris, NOT covered by ceiling A): G %.2f ohm f %.4f GHz  G/(Z0 k 103.3 mm/2) %.4f  identity without the iris term %.3f'%(s['G'],s['k']*299.792458/2/np.pi,2*s['y']/103.3,s['id']+1)); need(abs(s['G']/270-1)<.01,'published 270 ohm'); need(s['id']<-.05,'identity needs the iris term')
# half ellipsoid on a flat lid, radius 29.5 mm, height fitted to 4.3 GHz; origin at .4 of the height
def half(h,n=12): return polar(lambda t:1/np.hypot(np.sin(t)/29.5,np.cos(t)/h),np.pi/2,n,.09,.4*h)
k43=2*np.pi*4.3/299.792458; h=brentq(lambda h:half(h,6)['k']-k43,18,90,xtol=1e-3); rep('half ellipsoid, height %.1f mm, 4.3 GHz'%h,half(h))
def post(a_,l,gap,n,q=.5):
    gr=lambda c,lo,hi,s:np.concatenate([[lo],c-(c-lo)*q**np.arange(1,s),[c],c+(hi-c)*q**np.arange(s-1,0,-1),[hi]]); f=lambda b,c:np.concatenate([np.linspace(b[i],b[i+1],2*c+1)[(i>0):] for i in range(len(b)-1)])
    X,Y=np.meshgrid(f(gr(a_,0,1,n),2),f(gr(l,0,l+gap,n),3),indexing='ij'); m=np.ones((4*n,6*n),bool); m[:2*n,:3*n]=False; return solve(X,Y-(l+gap)/2,m,.8*np.pi/2/(l+.3),no)
for a_,l,gap in ((.28,2.,.5),(.28,4.,1.),(.28,8.,1.),(.28,1.,.1)):
    c,s=post(a_,l,gap,7),post(a_,l,gap,12); al=2**.5*s['k']*s['ball']; rep('post radius %.2f height %.1f gap %.1f (outer 1)'%(a_,l,gap),s,s['ball'],'G on coarser mesh %.2f; k ball %.3f; ceiling D %s ohm'%(c['G'],s['k']*s['ball'],'%.0f'%(Z0/2**.5*np.tan(al)) if al<np.pi/2 else 'none')); need(al>=np.pi/2 or s['G']<Z0/2**.5*np.tan(al),'ceiling D'); need(abs(c['G']/s['G']-1)<1e-3,'two meshes')
print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
end()
