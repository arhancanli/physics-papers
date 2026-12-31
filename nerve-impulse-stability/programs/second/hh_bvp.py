# Floating point: travelling pulses of the Hodgkin-Huxley equations as a boundary value problem.
# Piecewise polynomials (degree p per cell, collocation at Gauss points), Newton with sparse LU, projected boundary conditions; no shooting.
# z = t + x/theta; V''=K(V'+G), w'=phi(alpha(1-w)-beta w).
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, scipy.linalg as la, resource, sys
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>280: sys.exit('memory %.0f MB: stop'%m)
    return m
import os
PULSE=os.environ.get('PULSE','fast')  # which pulse the certificates treat
CFG=dict(fast=dict(tag='',xL=-1.8,xN=20.,g=(-.4,2.6,-1.8,20.,.01),lam=-.4,base=3e-9,rK=1e-9,hs=.005),slow=dict(tag='_slow',xL=-13.,xN=24.,g=(-6.,6.,-13.,24.,.03),lam=.2,base=3e-8,rK=1e-8,hs=.02))[PULSE]
GK,GL,EK,ENA,EL=36.,.3,-12.,115.,10.613
def psi(x):  # x/(e^x-1) with first two derivatives
    x=np.asarray(x,float); s=np.abs(x)<1e-3; y=np.where(s,1.,x); e=np.expm1(y)
    f=np.where(s,1-x/2+x*x/12,y/e); d=np.where(s,-.5+x/6-x**3/180,(e-y*(e+1))/e**2)
    return f,d
def rates(V):
    V=np.asarray(V,float)
    f,d=psi((10-V)/10); an,dan=.1*f,-.01*d
    bn=.125*np.exp(-V/80); dbn=-bn/80
    f,d=psi((25-V)/10); am,dam=f,-.1*d
    bm=4*np.exp(-V/18); dbm=-bm/18
    ah=.07*np.exp(-V/20); dah=-ah/20
    bh=1/(np.exp((30-V)/10)+1); dbh=bh*(1-bh)/10
    return np.array([an,am,ah]),np.array([bn,bm,bh]),np.array([dan,dam,dah]),np.array([dbn,dbm,dbh])
def coef(V,w,phi,gna=120.):   # g, G_i, gam_i, F_i
    n,m,h=w; a,b,da,db=rates(V)
    g=GK*n**4+gna*m**3*h+GL
    Gi=np.array([4*GK*n**3*(V-EK),3*gna*m*m*h*(V-ENA),gna*m**3*(V-ENA)])
    return g,Gi,phi*(a+b),phi*(da*(1-w)-db*w)
def Gfun(V,w,gna=120.):
    n,m,h=w; return GK*n**4*(V-EK)+gna*m**3*h*(V-ENA)+GL*(V-EL)
def field(X,K,phi,gna=120.):
    V,P,w=X[0],X[1],X[2:]; a,b,_,_=rates(V)
    return np.concatenate([[P],[K*(P+Gfun(V,w,gna))],phi*(a*(1-w)-b*w)])
def jac(X,K,phi,gna=120.,lam=0.):
    g,Gi,ga,F=coef(X[0],X[2:],phi,gna); J=np.zeros((5,5)+np.shape(X[0]))
    J[0,1]=1; J[1,0]=K*(g+lam); J[1,1]=K; J[1,2:]=K*Gi
    for i in range(3): J[2+i,0]=F[i]; J[2+i,2+i]=-ga[i]-lam
    return J
def rest(gna=120.):
    V=0.
    for _ in range(60):
        a,b,da,db=rates(V); w=a/(a+b); dw=(da*b-a*db)/(a+b)**2
        g,Gi,_,_=coef(V,w,1.,gna); V=V-Gfun(V,w,gna)/(g+Gi@dw)
    a,b,_,_=rates(V); return np.concatenate([[V,0.],a/(a+b)])
def bcs(K,phi,gna):
    A=jac(rest(gna),K,phi,gna); e,L,Rv=la.eig(A,left=True); i=np.argmax(e.real)
    v=Rv[:,i].real; v=v/np.linalg.norm(v)*np.sign(v[0]); l=L[:,i].real; l=l/(l@v)
    q,_=np.linalg.qr(np.column_stack([v,np.eye(5)[:,1:]])); return q[:,1:].T*np.sign(np.diag(q[1:,1:]))[:,None],l,e
class Col:
    def __init__(s,mesh,p=7):
        s.x=np.asarray(mesh,float); s.p=p; s.M=len(mesh)-1; s.h=np.diff(s.x)
        s.xi=(1-np.cos(np.pi*np.arange(p+1)/p))/2; t,s.gw=np.polynomial.legendre.leggauss(p); s.gp=(t+1)/2; s.gw=s.gw/2
        T=lambda y:np.polynomial.chebyshev.chebvander(2*y-1,p)
        Vi=np.linalg.inv(T(s.xi)); s.I=T(s.gp)@Vi
        dT=np.column_stack([np.polynomial.chebyshev.chebval(2*s.gp-1,np.polynomial.chebyshev.chebder(np.eye(p+1)[j])) if j else 0*s.gp for j in range(p+1)])*2
        s.D=dT@Vi; s.Vi=Vi; s.N=p*s.M+1
        s.z=np.append((s.x[:-1,None]+s.h[:,None]*s.xi[None,:-1]).ravel(),s.x[-1])
        s.idx=np.arange(s.M)[:,None]*p+np.arange(p+1)[None]
        s.i0=int(np.argmin(np.abs(s.z)))
    def ev(s,X,z):  # evaluate piecewise polynomial X (5,N)
        k=np.clip(np.searchsorted(s.x,z,side='right')-1,0,s.M-1); y=(z-s.x[k])/s.h[k]
        B=np.polynomial.chebyshev.chebvander(2*y-1,s.p)@s.Vi
        return np.einsum('qj,cqj->cq',B,X[:,s.idx[k]])
    def blocks(s,J):  # J (5,5,M,p) at Gauss points -> sparse collocation matrix D/h - J I
        M,p=s.M,s.p; 
        B=np.einsum('qj,k,ab->kqajb',s.D,1/s.h,np.eye(5))-np.einsum('abkq,qj->kqajb',J,s.I)
        r=(np.arange(M)[:,None,None]*p+np.arange(p)[None,:,None])*5+np.arange(5)
        c=s.idx[:,:,None]*5+np.arange(5)
        R=np.broadcast_to(r[:,:,:,None,None],B.shape); C=np.broadcast_to(c[:,None,None,:,:],B.shape)
        return R.ravel(),C.ravel(),B.ravel()
    def system(s,X,K,phi,gna,V0):
        Xg=np.einsum('qj,ckj->ckq',s.I,X[:,s.idx]); dX=np.einsum('qj,ckj,k->ckq',s.D,X[:,s.idx],1/s.h)
        F=field(Xg,K,phi,gna); res=(dX-F).transpose(1,2,0).ravel(); n=5*s.N; m=5*s.M*s.p
        R,C,B=s.blocks(jac(Xg,K,phi,gna))
        fK=-np.zeros_like(F); fK[1]=-(Xg[1]+Gfun(Xg[0],Xg[2:],gna)); fp=np.zeros_like(F); fp[2:]=-F[2:]/phi
        r0=rest(gna); Q,l,_=bcs(K,phi,gna); xl=X[:,0]-r0; xr=X[:,-1]-r0
        bc=lambda K,phi:(lambda q:np.concatenate([q[0]@xl,[q[1]@xr,X[0,s.i0]-V0]]))(bcs(K,phi,gna))
        b0=bc(K,phi); d=1e-6; bK=(bc(K+d,phi)-bc(K-d,phi))/2/d; bp=(bc(K,phi+d)-bc(K,phi-d))/2/d
        rr=[R];cc=[C];vv=[B]
        for i in range(4): rr.append(np.full(5,m+i)); cc.append(np.arange(5)); vv.append(Q[i])
        rr.append(np.full(5,m+4)); cc.append(5*(s.N-1)+np.arange(5)); vv.append(l)
        rr.append([m+5]); cc.append([5*s.i0]); vv.append([1.])
        for j,(q,b) in enumerate(((fK,bK),(fp,bp))):
            rr.append(np.arange(m+6)); cc.append(np.full(m+6,n+j)); vv.append(np.concatenate([q.transpose(1,2,0).ravel(),b]))
        return np.concatenate([res,b0]),sp.csc_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),shape=(m+6,n+2))
    def newton(s,X,K,phi,gna=120.,V0=50.,tan=None,Y0=None,ds=0.,tol=1e-11,it=14,verbose=False):
        n=5*s.N
        for k in range(it):
            r,A=s.system(X,K,phi,gna,V0)
            if tan is None: last=sp.csc_matrix(([1.],([0],[n+1])),shape=(1,n+2)); e=0.
            else: last=sp.csc_matrix(tan[None]); e=tan@(np.concatenate([X.T.ravel(),[K,phi]])-Y0)-ds
            lu=sla.splu(sp.vstack([A,last]).tocsc()); dY=-lu.solve(np.append(r,e))
            t=min(1.,30/np.abs(dY[:n].reshape(-1,5)[:,0]).max()); X=X+t*dY[:n].reshape(-1,5).T; K+=t*dY[n]; phi+=t*dY[n+1]
            if verbose: print('   newton',k,'res %.1e step %.1e K %.10f'%(np.abs(r).max(),np.abs(dY).max(),K))
            if np.abs(dY).max()<tol*100: break
        else: return None
        q=lu.solve(np.append(np.zeros(n+1),1.)); W=np.concatenate([np.tile([1/100,1/300,1,1,1],s.N)/np.sqrt(s.N),[1/3,1/3]])
        return X,K,phi,q,W,k
    def eigen(s,X,K,phi,gna,shifts,nev=10):  # eigenvalues of the linearisation, Dirichlet ends, piecewise polynomials: S y = lam M y
        Xg=np.einsum('qj,ckj->ckq',s.I,X[:,s.idx]); J=jac(Xg,K,phi,gna); m=5*s.M*s.p; n=5*s.N
        R,C,B=s.blocks(J); L=np.zeros_like(J); L[1,0]=K; 
        for i in range(3): L[2+i,2+i]=-1
        R2,C2,B2=s.blocks(L); D0=s.blocks(0*L)[2]; B2=-(B2-D0)
        bc_r=[m,m+1,m+2,m+3,m+4]; bc_c=[0,2,3,4,5*(s.N-1)]
        S=sp.csc_matrix((np.append(B,np.ones(5)),(np.append(R,bc_r),np.append(C,bc_c))),shape=(n,n)); Mm=sp.csc_matrix((B2,(R2,C2)),shape=(n,n))
        out=[]
        for sg in shifts:
            lu=sla.splu((S-sg*Mm).astype(complex)); op=sla.LinearOperator((n,n),matvec=lambda v:lu.solve(Mm@v),dtype=complex)
            nu=sla.eigs(op,k=nev,which='LM',return_eigenvectors=False,tol=1e-10,v0=np.ones(n)); lam=sg+1/nu; rad=1/np.abs(nu).min()
            out.append((sg,lam,rad))
        return out
def guess(phi=3**1.22,gna=120.,T=48.,L=100.,dx=.05,dt=.01):  # pulse by simulation of the cable equation (diffusion 1)
    n=int(L/dx)+1; r0=rest(gna); V=np.full(n,r0[0]); V[:int(3/dx)]=70.; w=np.repeat(r0[2:,None],n,1); q=dt/dx**2/2
    ab=np.zeros((3,n)); ab[0,1:]=-q; ab[2,:-1]=-q; ab[1]=1+2*q; ab[0,1]=ab[2,-2]=-2*q
    i1,i2=int(.5*n),int(.6*n); rec=[]; v2=[]
    for k in range(int(T/dt)):
        a,b,_,_=rates(V); tau=phi*(a+b); wi=a/(a+b); w=wi+(w-wi)*np.exp(-tau*dt)
        nn,m,h=w; g=GK*nn**4+gna*m**3*h+GL; I=GK*nn**4*EK+gna*m**3*h*ENA+GL*EL
        lap=np.empty(n); lap[1:-1]=V[2:]-2*V[1:-1]+V[:-2]; lap[0]=2*(V[1]-V[0]); lap[-1]=2*(V[-2]-V[-1])
        M=ab.copy(); M[1]+=dt*g; V=la.solve_banded((1,1),M,V+q*lap+dt*I)
        rec.append([V[i1],*w[:,i1]]); v2.append(V[i2])
    rec=np.array(rec).T; v2=np.array(v2); t=np.arange(len(v2))*dt
    if rec[0].max()<50 or v2.max()<50: return None
    j1=np.argmax(rec[0]>50); j2=np.argmax(v2>50); th=(i2-i1)*dx/(t[j2]-t[j1]); return t-t[j1],rec,th*th
