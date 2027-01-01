# Second program for designs with ring currents: finite volumes in s=r^2 and z (upper half), flux function psi = 1 in the copper, 0 on axis and wall; copper border cut exactly along grid edges.
# Arguments: heights H/R (default .6 1 1.27 1.6).  g^2 = (MLT/W) C1, C1 = (integral of B^2)/flux^2 = reluctance of the core at mu=1.   uniform: constant current density;  graded: density proportional to 1/r.
import numpy as np, sys, resource, scipy.sparse as sp, scipy.sparse.linalg as sl
from scipy.optimize import minimize
pi=np.pi
def energy(phi,s,z,weight=True,top=True,side=True):   # phi(r,z)<=0 in the copper; returns integral |grad psi|^2/r dr dz over the full height
    S,Z=np.meshgrid(s,z,indexing='ij');f=phi(np.sqrt(S),Z);cu=f<=1e-12;ns,nz=S.shape;hs=np.diff(s);hz=np.diff(z)
    ds=np.r_[hs[0]/2,(hs[1:]+hs[:-1])/2,hs[-1]/2];dz=np.r_[hz[0]/2,(hz[1:]+hz[:-1])/2,hz[-1]/2];lo=np.r_[s[0],(s[1:]+s[:-1])/2];hi=np.r_[(s[1:]+s[:-1])/2,s[-1]]
    lg=.5*np.log(np.maximum(hi,1e-300)/np.maximum(lo,1e-300)) if weight else .5*ds;lg[0]=lg[0] if s[0]>0 else 0
    idx=np.arange(ns*nz).reshape(ns,nz);fix=cu.copy();fix[0]|=side;fix[-1]|=side;fix[:,-1]|=top;val=cu.astype(float)
    def edge(a,b,fa,fb,g):         # conductance enlarged where the copper border cuts the edge
        t=np.ones(fa.shape);m=(fa<=1e-12)!=(fb<=1e-12);t[m]=(np.maximum(fa,fb)/np.maximum(abs(fa-fb),1e-300))[m];return a.ravel(),b.ravel(),(g/np.clip(t,1e-3,1)).ravel()
    A1=edge(idx[:-1],idx[1:],f[:-1],f[1:],2*dz[None,:]/hs[:,None]);A2=edge(idx[:,:-1],idx[:,1:],f[:,:-1],f[:,1:],lg[:,None]/hz[None,:])
    a,b,g=[np.concatenate(q) for q in zip(A1,A2)];n=ns*nz;K=sp.csr_matrix((np.r_[-g,-g],(np.r_[a,b],np.r_[b,a])),shape=(n,n));K=K-sp.diags(np.asarray(K.sum(1)).ravel());F=fix.ravel();v=val.ravel()
    free=np.flatnonzero(~F);v[free]=sl.spsolve(K[free][:,free].tocsc(),-K[free][:,F]@v[F]);return 2*(g*(v[a]-v[b])**2).sum()
def section(phi,R,H,n=1200):       # area, int r dA, int dA/r  (full height)
    r=(np.arange(n)+.5)/n*R;z=(np.arange(n)+.5)/n*H/2;d=R/n*H/2/n;Q,Z=np.meshgrid(r,z,indexing='ij');e=.5*max(R,H/2)/n;f=phi(Q,Z);c=(f<=0);return 2*d*c.sum(),2*d*(c*Q).sum(),2*d*(c/Q).sum()
def g(phi,R,H,n=(160,100),s=None,z=None):
    s=np.linspace(0,1,n[0]+1)*R*R if s is None else s;z=np.linspace(0,1,n[1]+1)*H/2 if z is None else z;E=energy(phi,s,z);W,r1,r_1=section(phi,R,H);return np.sqrt(r1*E)/W,np.sqrt(E/r_1),E/2/pi
def pot(A,H,h,E,F,m=1,hole=0.):            # plain pot core: lengths as in the table, grid lines on all edges
    r=np.r_[np.linspace((hole/2)**2,(F/2)**2,40*m+1),np.linspace((F/2)**2,(E/2)**2,40*m+1)[1:],np.linspace((E/2)**2,(A/2)**2,30*m+1)[1:]];z=np.r_[np.linspace(0,h/2,30*m+1),np.linspace(h/2,H/2,30*m+1)[1:]]
    phi=lambda q,y:np.maximum(np.maximum(F/2-q,q-E/2),y-h/2);e=energy(phi,r,z);MLT=pi*(E+F)/2;W=h*(E-F)/2;return np.sqrt(MLT/W*e/2/pi),e/2/pi
if __name__=='__main__':
    s=np.r_[np.linspace(0,.25,41),np.linspace(.25,.64,41)[1:],np.linspace(.64,1,41)[1:]];tube=energy(lambda r,z:np.maximum(.5-r,r-.8),s,np.linspace(0,50,101),top=False)/2/pi
    s=np.linspace(.09,1,200);disc=[energy(lambda r,z:z-.1,s,np.linspace(0,.3,61),w,True,False)/2/pi for w in (True,False)]
    print('controls with known answer: straight flux %.3f (by hand %.3f), radial flux %.4f (by hand %.4f), the same without the weight 1/r %.4f (must differ)'%(tube,100/pi*(1/.25+1/.36),disc[0],2*np.log(1/.3)/(2*pi*.2),disc[1]),flush=True)
    for H in (list(map(float,sys.argv[1:])) or (.6,1.,1.27,1.6)):
        R=1.
        def sh(p):
            rc,a,b,q=p;q=max(q,1.2);return lambda r,z:(abs((r-rc)/a)**q+abs(z/b)**q)**(1/q)-1
        def cost(p,k=0,n=(90,60)):
            rc,a,b,q=p
            if min(a,b)<.05 or rc-a<.1 or rc+a>.97 or b>.48*H or q>12: return 99
            return g(sh(p),R,H,n)[k]
        o=minimize(cost,[.62,.2,.3*H,3.],method='Nelder-Mead',options=dict(maxiter=170,xatol=1e-3,fatol=1e-4));p=o.x;f=[g(sh(p),R,H,n) for n in ((120,80),(240,160))]
        pr=lambda p:99 if min(p)<=.02 or p[0]+p[1]>.97 or p[2]>.97*H else pot(2,H,p[2],2*(p[0]+p[1]),2*p[0])[0]
        q=minimize(pr,[.5,.3,.6*H],method='Nelder-Mead',options=dict(maxiter=120,xatol=1e-3,fatol=1e-4))
        print('H/R %.2f: rounded section centre %.3f half width %.3f half height %.3f exponent %.2f -> g uniform %.3f %.3f, graded %.3f %.3f | plain pot %.3f post %.3f window %.3f x %.3f'%(H,*p,f[0][0],f[1][0],f[0][1],f[1][1],q.fun,*q.x),flush=True)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
