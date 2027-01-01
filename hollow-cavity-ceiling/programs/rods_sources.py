"""Rods in a flat disc, own method: point sources (Y0) inside the rods and outside the disc, no mesh.
u = H along the axis, Helmholtz, du/dn = 0 on all metal. share = 2 int u^2/(R contour u^2). int u^2 by direct quadrature, never by the identity."""
import numpy as np, resource
from scipy.special import y0,y1,j0,j1,jn_zeros
from scipy.optimize import minimize_scalar
bad=[]
def need(ok,what):
    if not ok: bad.append(what); print('FAILED:',what)
def end():
    print('all tests of this program passed' if not bad else 'TESTS FAILED: %d'%len(bad)); raise SystemExit(bool(bad))
def setup(M,c,A,B,R,ns,no,al,gap,nb=40,nq=24):
    w=np.pi/M; S=[]
    for c_,a,b in zip(c,A,B):
        f=np.sqrt(a*a-b*b); mu=np.arctanh(b/a)*al; t=(np.arange(ns)+.5)*np.pi/ns; S.append(np.c_[c_+f*np.sinh(mu)*np.cos(t),f*np.cosh(mu)*np.sin(t)])
    t=(np.arange(no)+.5)*w/no; S.append((R+gap)*np.c_[np.cos(t),np.sin(t)]); S=np.concatenate(S)
    X=[];N=[];W=[];part=[]
    for c_,a,b in zip(c,A,B):
        t=(np.arange(nb)+.5)*np.pi/nb; D=np.hypot(b*np.sin(t),a*np.cos(t)); X.append(np.c_[c_+b*np.cos(t),a*np.sin(t)]); N.append(-np.c_[a*np.cos(t),b*np.sin(t)]/D[:,None]); W.append(D*np.pi/nb); part+=[0]*nb
    t=(np.arange(nq)+.5)*w/nq; X.append(R*np.c_[np.cos(t),np.sin(t)]); N.append(np.c_[np.cos(t),np.sin(t)]); W.append(np.full(nq,R*w/nq)); part+=[1]*nq
    return S,np.concatenate(X),np.concatenate(N),np.concatenate(W),np.array(part),w
def fields(k,X,S,M,grad=True):
    U=np.empty((len(X),len(S)+1)); G=np.empty((len(X),len(S)+1,2)) if grad else None; th=2*np.pi*np.arange(M)/M; cs,sn=np.cos(th),np.sin(th)
    for i,(sx,sy) in enumerate(S):
        u=0;gx=0;gy=0
        for sg in (1,-1):
            px=sx*cs-sg*sy*sn; py=sx*sn+sg*sy*cs; dx=X[:,:1]-px; dy=X[:,1:]-py; r=np.hypot(dx,dy); u=u+y0(k*r).sum(1)
            if grad: q=-k*y1(k*r)/r; gx=gx+(q*dx).sum(1); gy=gy+(q*dy).sum(1)
        U[:,i]=u
        if grad: G[:,i,0]=gx; G[:,i,1]=gy
    r=np.hypot(*X.T); U[:,-1]=j0(k*r)
    if grad: G[:,-1]=(-k*j1(k*r)/np.maximum(r,1e-12))[:,None]*X
    return U,G
def area(M,c,A,B,R):
    w=np.pi/M; g,gw=np.polynomial.legendre.leggauss(12); ed=[0.]; P=[];Q=[]
    def add(r,wr,lo):
        t=lo+(w-lo)*(g+1)/2; P.append(np.c_[r*np.cos(t),r*np.sin(t)]); Q.append(wr*r*gw*(w-lo)/2)
    lo=0.
    for c_,a,b in list(zip(c,A,B))+[(None,0,0)]:
        hi=R if c_ is None else c_-b; n=max(1,int(np.ceil((hi-lo)/4.)))
        for i in range(n):
            for x,wx in zip(g,gw): add(lo+(hi-lo)*(i+(x+1)/2)/n,wx*(hi-lo)/2/n,0.)
        if c_ is not None:
            g2,w2=np.polynomial.legendre.leggauss(24)
            for x,wx in zip(g2,w2):
                ph=(x+1)*np.pi/2; r=c_-b*np.cos(ph); wr=b*np.sin(ph)*wx*np.pi/2   # circle r cuts the ellipse once
                p=(b*b-a*a); ct=np.roots([p,2*c_*b,c_*c_+a*a-r*r]); ct=ct[np.argmin(abs(ct))].real; ct=np.clip(ct,-1,1); add(r,wr,np.arctan2(a*np.sqrt(1-ct*ct),c_+b*ct))
            lo=c_+b
    return np.concatenate(P),np.concatenate(Q)
def mode(M,c,A,B,R,k0,dk,ns,no,al=.35,gap=1.6,dirichlet=False,pts=13):
    S,X,N,W,part,w=setup(M,c,A,B,R,ns,no,al,gap); rg=np.random.default_rng(3); hi=c[0]-B[0]-.2; lo=max(.1,hi-3); rr=lo+(hi-lo)*rg.random(40); tt=w*rg.random(40); I=np.c_[rr*np.cos(tt),rr*np.sin(tt)]
    def sig(k,vec=False):
        U,G=fields(k,X,S,M); D=(U if dirichlet else np.einsum('ijk,ik->ij',G,N))*np.sqrt(W)[:,None]; V,_=fields(k,I,S,M,False); K=np.vstack([D,V]); sc=np.linalg.norm(K,axis=0); q,r=np.linalg.qr(K/sc); u,s,vt=np.linalg.svd(r,full_matrices=False); keep=s>1e-13*s[0]; Q=q@u[:,keep]; a,b,d=np.linalg.svd(Q[:len(X)],full_matrices=False)
        return b[-1] if not vec else (b[-1],(vt[keep].T@(d[-1]/s[keep]))/sc,U,G)
    ks=np.linspace(k0-dk,k0+dk,pts); v=[sig(k) for k in ks]; i=next(j for j in range(1,pts-1) if v[j]<min(v[j-1],v[j+1])) if dirichlet else int(np.argmin(v)); o=minimize_scalar(sig,bounds=(ks[max(i-1,0)],ks[min(i+1,pts-1)]),method='bounded',options=dict(xatol=1e-10)); k=o.x
    s,co,U,G=sig(k,True); u=U@co; gr=np.einsum('ijk,j->ik',G,co); tn=gr[:,0]*-N[:,1]+gr[:,1]*N[:,0]; H=(W*u*u).sum(); E=(W*tn*tn).sum()/k**2; xn=(X*N).sum(1)
    P,Q=area(M,c,A,B,R); I2=0.
    for a in range(0,len(P),400): I2+=(Q[a:a+400]*(fields(k,P[a:a+400],S,M,False)[0]@co)**2).sum()
    if dirichlet: dn=(gr*N).sum(1); F=(W*dn*dn).sum(); return dict(k=k,res=s,plane=2*k*k*I2/R/F,ident=(W*xn*dn*dn).sum()/2/k**2/I2-1,bad=(W*abs(xn)*dn*dn).sum()/2/k**2/I2-1,ceil=(2/R+2/(5*R))/(F/k**2/I2+2/(5*R)))
    return dict(bad=(W*xn*(u*u+tn*tn/k**2)).sum()/2/I2-1,k=k,share=2*I2/R/H,e=E/H,res=s,ident=(W*xn*(u*u-tn*tn/k**2)).sum()/2/I2-1)
def box(s,R):
    b=(0,0)
    for l in np.linspace(.03,1,800): x=(np.pi/(l*R*s['k']))**2; b=max(b,((1+x)/(np.hypot(1,l/2)*((1+x*s['e'])/s['share']+2*x/l)),l))
    return b
CASES=((1,25,[17.5553],[.7798],[.2872],6,3.59,.01,1.0338),(3,319,[229.3761,231.9322,234.4383],[.879,.7974,.6971],[.3528,.3381,.287],75,45.05,.04,1.1409))
if __name__=='__main__':
    for n,M,c,A,B,z,wl,dw,want in CASES:
        R=jn_zeros(1,z)[-1]
        for ns,no in ((12,10),(16,13)):
            c,A,B=map(np.array,(c,A,B)); s=mode(M,c,A,B,R,wl*2*np.pi/R,dw*2*np.pi/R,ns,no); b=box(s,R); print('rings %d of %d rods, sources %d and %d: R/wavelength %.4f share %.5f e2/b2 on wall %.4f residual %.0e identity error %.0e control %.2f; closed box of height %.3f R: share %.4f'%(n,M,ns,no,s['k']*R/2/np.pi,s['share'],s['e'],s['res'],s['ident'],s['bad'],b[1],b[0]),flush=True)
        need(abs(s['share']-want)<3e-4,'share of the rods'); need(abs(s['ident'])<1e-4<abs(s['bad']),'identity and control')
    need(b[0]>1.11,'box')
    for M,c in ((4,[5.]),(6,[5.]),(8,[3.5,7.])):   # TM modes, rods of radius .8 in a pipe of radius 10, lowest mode without sign change between equal sectors
        s=mode(M,np.array(c),np.full(len(c),.805),np.full(len(c),.8),10.,.62,.38,12,10,pts=60,gap=3.,dirichlet=True); print('TM mode, %d x %d rods of radius .08 Rc: k Rc %.4f residual %.0e Rellich in the plane, error %.0e, control (sign on the rods reversed) %.2f; share of ceiling C at L = 5 Rc %.4f'%(len(c),M,10*s['k'],s['res'],s['ident'],s['bad'],s['ceil']),flush=True)
        need(abs(s['ident'])<1e-3 and s['ceil']<1,'ceiling C with rods'); need(s['bad']>.01,'control C')
    print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6); end()
