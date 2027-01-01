"""Second program for the rods, finite elements: flat disc radius R, H along the axis, N rings of M elliptic rods (half axes A along the ring, B radial).
share = 2 int h2/(R contour h2); the star-shaped ceiling is 1, the any-shape bound with film is 2 int h2 <= R (contour h2 + contour_{x.n<0} e2)."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, sys, time, resource
from scipy.special import jn_zeros
from scipy.spatial import cKDTree
from scipy.sparse.csgraph import connected_components
NEV=8; S0=1.15
bad=[]
def need(ok,what):
    if not ok: bad.append(what); print('FAILED:',what)
def end():
    print('all tests of this program passed' if not bad else 'TESTS FAILED: %d'%len(bad)); raise SystemExit(bool(bad))

g,gw=np.polynomial.legendre.leggauss(4); N1=lambda t:np.array([t*(t-1)/2,1-t*t,t*(t+1)/2]); D1=lambda t:np.array([t-.5,-2*t,t+.5])
def mesh(M,c,A,B,R,d,q):
    w=np.pi/M; nt,ns,no=3*q,4*q,4*q; el=[]
    def block(P,nu,nv):      # P(u,v) -> x,y on the unit square, 2nu+1 by 2nv+1 nodes
        u,v=np.meshgrid(np.linspace(0,1,2*nu+1),np.linspace(0,1,2*nv+1),indexing='ij'); x,y=P(u,v)
        for i in range(nu):
            for j in range(nv): el.append(np.stack([x[2*i:2*i+3,2*j:2*j+3].ravel(),y[2*i:2*i+3,2*j:2*j+3].ravel()]))
    lo=0.
    for c_,A_,B_ in zip(c,A,B):
        a,b=lo,c_-d; block(lambda u,v:((a+(b-a)*u)*np.cos(w*v),(a+(b-a)*u)*np.sin(w*v)),max(2,int(np.ceil((b-a)*1.1*q))),nt)
        L=2*nt+ns
        def P(u,v):
            s=u*L; r=np.where(s<=nt,c_+d,np.where(s>=nt+ns,c_-d,c_+d-2*d*(s-nt)/ns)); t=np.where(s<=nt,s/nt,np.where(s>=nt+ns,(L-s)/nt,1.))*w
            return (c_+B_*np.cos(np.pi*u))*(1-v)+r*np.cos(t)*v, A_*np.sin(np.pi*u)*(1-v)+r*np.sin(t)*v
        block(P,L,no); lo=c_+d
    a=lo; block(lambda u,v:((a+(R-a)*u)*np.cos(w*v),(a+(R-a)*u)*np.sin(w*v)),max(2,int(np.ceil((R-a)*1.1*q))),nt)
    E=np.array(el); pts=E.transpose(0,2,1).reshape(-1,2); _,ix,inv=np.unique(np.round(pts,7),axis=0,return_index=True,return_inverse=True); inv=inv.ravel()
    pr=cKDTree(pts[ix]).query_pairs(1e-6,output_type='ndarray'); one=np.arange(len(ix))   # equal points that rounding had kept apart (cracks in the mesh)
    G_=sp.coo_matrix((np.ones(len(pr)),(pr[:,0],pr[:,1])),(len(ix),)*2) if len(pr) else sp.coo_matrix((len(ix),)*2); nc,lab=connected_components(G_,directed=False)
    u=np.zeros((nc,2)); u[lab]=pts[ix]; return u,lab[inv].reshape(-1,9),w
def run(p,N,R,q=1,full=False,d=.62):
    M=p[0]*10; c,A,B=p[1:1+N],p[1+N:1+2*N],p[1+2*N:1+3*N]
    bad=M<8 or np.any(A<.03) or np.any(B<.02) or np.any(B>d-.08) or np.any(A>.93*(c-d)*np.sin(np.pi/M)) or np.any(np.diff(np.concatenate([[0],c,[R+d-.1]]))<2*d+.05)
    if bad: return None if full else 9.
    X,I,w=mesh(M,c,A,B,R,d,q); x,y=X.T; n=len(X); K=np.zeros((len(I),9,9)); Q=K.copy()
    for i in range(4):
        for j in range(4):
            f=np.outer(N1(g[i]),N1(g[j])).ravel(); a=np.outer(D1(g[i]),N1(g[j])).ravel(); b=np.outer(N1(g[i]),D1(g[j])).ravel()
            xa,xb,ya,yb=x[I]@a,x[I]@b,y[I]@a,y[I]@b; J=xa*yb-xb*ya; G=np.stack([(np.outer(yb,a)-np.outer(ya,b)),(np.outer(xa,b)-np.outer(xb,a))],2)
            K+=(gw[i]*gw[j]/abs(J))[:,None,None]*np.einsum('eik,ejk->eij',G,G); Q+=(gw[i]*gw[j]*abs(J))[:,None,None]*np.outer(f,f)
    r=np.repeat(I,9,1).ravel(); s=np.tile(I,(1,9)).ravel(); K=sp.csc_matrix((K.ravel(),(r,s)),(n,n)); Q=sp.csc_matrix((Q.ravel(),(r,s)),(n,n))
    lam,V=sl.eigsh(K,NEV,Q,sigma=S0,v0=np.random.default_rng(0).normal(size=n))
    e=np.concatenate([np.column_stack([I[:,t],I[:,4]]) for t in ([0,1,2],[6,7,8],[0,3,6],[2,5,8])]); key=np.sort(e[:,[0,2]],1); _,ix,ct=np.unique(key,axis=0,return_index=True,return_counts=True); e=e[ix[ct==1]]
    m=e[:,1]; th=np.arctan2(y[m],x[m]); rr=np.hypot(x[m],y[m]); e=e[(rr>1e-6)&(th>1e-7)&(th<w-1e-7)]; best=None
    for z in range(NEV):
        k=np.sqrt(abs(lam[z])); 
        if not .8<k<1.25: continue
        u=V[:,z]; W=u@(Q@u); H=Em=Ea=id_=0.
        for t,wt in zip(g,gw):
            a,b=N1(t),D1(t); px,py,tx,ty=x[e[:,:3]]@a,y[e[:,:3]]@a,x[e[:,:3]]@b,y[e[:,:3]]@b; D=np.hypot(tx,ty); nx,ny=ty/D,-tx/D
            xn=(px*nx+py*ny)*np.sign(nx*(px-x[e[:,3]])+ny*(py-y[e[:,3]])); h2=(u[e[:,:3]]@a)**2; e2=(u[e[:,:3]]@b/D/k)**2
            H+=(wt*D*h2).sum(); Ea+=(wt*D*e2).sum(); Em+=(wt*D*e2*(xn<0)).sum(); id_+=(wt*D*xn*(h2-e2)).sum()
        v=dict(k=k,share=2*W/H/R,idn=id_/2/W-1,joint=2*W/R/(H+Em),e=Ea/H)
        if best is None or v['share']>best['share']: best=v
    return best if full else (-best['share'] if best else 9.)
if __name__=='__main__':
    R=jn_zeros(1,6)[-1]; p=np.array([2.5,17.5553,.7798,.2872])
    for q,d in ((2,.62),(3,.62),(3,.5)): s=run(p,1,R,q=q,full=True,d=d); print('one ring, mesh %d, d %.2f: R/wavelength %.4f share %.5f identity error %.0e'%(q,d,s['k']*R/2/np.pi,s['share'],s['idn']),flush=True)
    need(abs(s['share']-1.0338)<2e-4,'one ring'); S0=s['k']**2; R=jn_zeros(1,75)[-1]; c=[229.3761,231.9322,234.4383]; A=[.879,.7974,.6971]; B=[.3528,.3381,.287]
    for q in (1,2): s=run(np.r_[31.9,c,A,B],3,R,q=q,full=True); print('three rings, mesh %d: R/wavelength %.4f share %.5f identity error %.0e'%(q,s['k']*R/2/np.pi,s['share'],s['idn']),flush=True)
    need(abs(s['share']-1.1409)<5e-4,'three rings'); s=run(np.r_[31.9,c,B,np.minimum(A,.5)],3,R,q=2,full=True); print('control, rods turned by 90 degrees: share %.4f'%s['share']); need(s['share']<1,'control')
    print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6); end()
