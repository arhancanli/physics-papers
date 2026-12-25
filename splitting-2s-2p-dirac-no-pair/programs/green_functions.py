#!/usr/bin/env python3
"""The same quantity as nopair_sum.py by a different method and without common code (floating point; NOT part of the proof).
dE = -(al/pi) int k dk sum_{eps=+,-} <f,P+(D-(E-k))^{-1}P+ f>, f = alpha.eps e^{ikz} phi_{a,m=1/2}, k along z, circular eps.
No eigenvalue problem, no splines, no multipole types: radial equations by mixed finite elements (G continuous of degree p, F discontinuous of
degree p-1, static condensation), P+ by an integral over a vertical line in the gap of D.
Also computed: the part of the intermediate states with NEGATIVE energy, which the no-pair model leaves out.
Usage: green_functions.py [LAM alpha1 ...] [--control].  Default: 0.3 .2828 .2 .1414 .1 (about 20 s, 100 MB). Environment: NK (photon nodes), P (degree), HF (mesh).
--control: wrong relative sign of the lower component of alpha_z e^{ikz} phi. The identity of the longitudinal photon must then fail."""
import sys,os,time,resource
import numpy as np
from numpy.polynomial import legendre as Lg
from scipy.special import jv
def rss():
    r=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if r>400: sys.exit("RESULT fail: memory %.0f MB"%r)
    return r
def state(al,kap):            # exact n=2, j=1/2: r^g e^{-la r}(g0+g1 r ; f0+f1 r)
    g=np.sqrt(1-al*al); E=np.sqrt((1+g)/2); la=np.sqrt(1-E*E)
    M=np.array([[-al,0,kap-g,0],[g+kap,0,-al,0],[1-E,-al,la,kap-g-1],[-la,g+1+kap,-(1+E),-al],[0,1-E,0,la],[0,-la,0,-(1+E)]])
    M[2]=[1-E,-al,la,kap-g-1]
    u,s,vh=np.linalg.svd(M); return g,E,la,vh[-1],s
class FE:
    def __init__(s,al,Lam,p,hf):
        R=40/al; h=hf*min(5/Lam,2.5/al); g=[0.0,float(os.environ.get("R0","1e-6"))]
        while g[-1]<h: g.append(g[-1]*2.2)
        n=int(np.ceil((R-g[-1])/h)); g=np.array(g+list(g[-1]+(R-g[-1])*np.arange(1,n+1)/n)); s.g=g
        x,w=Lg.leggauss(p+8); hh=np.diff(g); s.nel=len(hh); s.p=p
        s.r=(g[:-1]+g[1:])[:,None]/2+hh[:,None]/2*x; s.w=hh[:,None]/2*w
        P=np.array([Lg.legval(x,np.eye(p+1)[j]) for j in range(p+1)]); dP=np.array([Lg.legval(x,Lg.legder(np.eye(p+1)[j])) for j in range(p+1)])
        bub=[(P[j]-P[j-2])/np.sqrt(4*j-2) for j in range(2,p+1)]; dbub=[(dP[j]-dP[j-2])/np.sqrt(4*j-2) for j in range(2,p+1)]
        ph=np.array(bub+[(1-x)/2,(1+x)/2]); dph=np.array(dbub+[-.5+0*x,.5+0*x])   # G basis: p-1 bubbles, left, right
        W=np.array([P[j]*np.sqrt(j+.5) for j in range(p)])
        # order: bubbles(p-1), F(p), left, right
        ni=2*p-1; N=ni+2; s.ni=ni; iG=np.r_[0:p-1,ni,ni+1]; iF=np.r_[p-1:ni]; s.iG,s.iF=iG,iF; s.ph,s.W=ph,W
        r,wq=s.r,s.w; V=-al/r; B0=np.zeros((s.nel,N,N)); B1=0*B0; S=0*B0
        put=lambda M,a,b,X: M.__setitem__(np.ix_(range(s.nel),a,b),X)
        put(B0,iG,iG,np.einsum('aq,eq,bq->eab',ph,wq*(1+V),ph)); put(B0,iF,iF,np.einsum('aq,eq,bq->eab',W,wq*(V-1),W))
        X=np.einsum('aq,eq,bq->eab',dph,wq*(2/hh)[:,None],W); put(B0,iG,iF,X); put(B0,iF,iG,X.transpose(0,2,1))
        X=np.einsum('aq,eq,bq->eab',ph,wq/r,W); put(B1,iG,iF,X); put(B1,iF,iG,X.transpose(0,2,1))
        put(S,iG,iG,np.einsum('aq,eq,bq->eab',ph,wq,ph)); put(S,iF,iF,np.einsum('aq,eq,bq->eab',W,wq,W)); s.B0,s.B1,s.S=B0,B1,S
    def load(s,fG,fF):       # (...,nel,nq) -> (...,nel,N)
        o=np.zeros(fG.shape[:-1]+(s.ni+2,)); o[...,s.iG]=np.einsum('...eq,eq,aq->...ea',fG,s.w,s.ph,optimize=True); o[...,s.iF]=np.einsum('...eq,eq,aq->...ea',fF,s.w,s.W,optimize=True); return o
    def quad(s,kap,z,b):     # z (nz,), b (nz or 1, nr, nel, N): returns b^T (h-z)^{-1} b, shape (nz,nr)
        ni=s.ni; A=(s.B0+kap*s.B1)[None]-z[:,None,None,None]*s.S[None]
        b=np.broadcast_to(b,(len(z),)+b.shape[1:]).transpose(0,2,3,1); bi,bb=b[:,:,:ni],b[:,:,ni:]
        X=np.linalg.solve(A[:,:,:ni,:ni],np.concatenate([A[:,:,:ni,ni:].astype(A.dtype),bi.astype(A.dtype)],-1)); XA,Xb=X[...,:2],X[...,2:]
        q=np.einsum('zeir,zeir->zr',bi,Xb); Sc=A[:,:,ni:,ni:]-np.einsum('zeia,zeib->zeab',A[:,:,:ni,ni:],XA); g=bb-np.einsum('zeia,zeir->zear',A[:,:,:ni,ni:],Xb)
        d=Sc[:,:-1,1,1]+Sc[:,1:,0,0]; o=Sc[:,1:-1,0,1]; gg=g[:,:-1,1]+g[:,1:,0]      # interior nodes 1..nel-1
        dd=d[:,0].copy(); yy=gg[:,0].copy(); q=q+yy*yy/dd[:,None]
        for i in range(1,s.nel-1):
            m=o[:,i-1]/dd; dd=d[:,i]-m*o[:,i-1]; yy=gg[:,i]-m[:,None]*yy; q=q+yy*yy/dd[:,None]
        return q
def CG(kap,m,up):
    l=kap if kap>0 else -kap-1
    if kap<0: v=(l+m+.5) if up else (l-m+.5); sg=1
    else: v=(l-m+.5) if up else (l+m+.5); sg=-1 if up else 1
    return sg*np.sqrt(max(v,0)/(2*l+1))
def Y3(l,L,l2,m):           # <Y_lm|Y_L0|Y_l2 m>, l2 in {0,1}, m in {0,1}
    if l<abs(m): return 0.0
    if l2==0: return (l==L)/np.sqrt(4*np.pi)
    if m==0:
        a=lambda n: n/np.sqrt(4*n*n-1.0); return np.sqrt(3/4/np.pi)*((a(L+1) if l==L+1 else 0)+(a(L) if l==L-1 else 0))
    c=-np.sqrt(3/8/np.pi)
    if l==L+1: return c*-np.sqrt((L+1)*(L+2)/((2*L+1)*(2*L+3.)))
    if l==L-1: return c*np.sqrt(L*(L-1)/((2*L-1.)*(2*L+1)))
    return 0.0
lof=lambda k: k if k>0 else -k-1
def ang(kap,mp,k2,pol):     # list of (L, coefficient) of sqrt(4pi(2L+1)) <Om_{kap mp}|Y_L0 sig|Om_{k2,1/2}>
    l,l2=lof(kap),lof(k2); out=[]
    if pol=='+': c=np.sqrt(2)*CG(kap,mp,True)*CG(k2,.5,False); ml=1
    elif pol=='-': c=np.sqrt(2)*CG(kap,mp,False)*CG(k2,.5,True); ml=0
    if pol in '+-':
        if c==0: return out
        for L in range(max(0,l-1),l+2):
            y=Y3(l,L,l2,ml)
            if y: out.append((L,np.sqrt(4*np.pi*(2*L+1))*c*y))
    else:                   # 'z': sigma_z ; '1': identity ; mp=1/2
        d={}
        for up in (True,False):
            c=CG(kap,.5,up)*CG(k2,.5,up)*(-1 if (pol=='z' and not up) else 1); ml=0 if up else 1
            if c:
                for L in range(max(0,l-1),l+2):
                    y=Y3(l,L,l2,ml)
                    if y: d[L]=d.get(L,0)+np.sqrt(4*np.pi*(2*L+1))*c*y
        out=[(L,c) for L,c in d.items() if abs(c)>1e-15]
    return out
SIGN=1   # --control: -1, wrong relative sign of the lower component
class Src:
    def __init__(s,fe,al,ks):
        s.fe=fe; s.x=ks[:,None,None]*fe.r; s.J={}; s.st=[]
        for kap in (-1,1):
            g,E,la,c,sv=state(al,kap); r=fe.r; pre=r**g*np.exp(-la*r); G,F=pre*(c[0]+c[1]*r),pre*(c[2]+c[3]*r); n=np.sqrt((fe.w*(G*G+F*F)).sum()); s.st.append((kap,G/n,F/n)); s.E=E
            s.sv=sv
    def j(s,L):
        if L not in s.J:
            for q in [q for q in s.J if q<L-4]: del s.J[q]
            s.J[L]=np.sqrt(np.pi/2/s.x)*jv(L+.5,s.x)
        return s.J[L]
    def f(s,kap,mp,a,pol):  # radial components (common phase removed): i^{L} relative signs kept
        k2,G,F=s.st[a]; up=ang(kap,mp,-k2,pol); lo=ang(-kap,mp,k2,pol)
        if pol=='1': up,lo=ang(kap,mp,k2,pol),ang(-kap,mp,-k2,pol)
        L0=[L for L,_ in up+lo]
        if not L0: return None
        L0=min(L0); z=np.zeros_like(s.x); u=z.copy(); v=z.copy()
        for L,c in up: u+=(-1)**((L-L0)//2)*c*s.j(L)
        for L,c in lo: v+=(-1)**((L-L0)//2)*c*s.j(L)
        # a.eps phi=(i F sig Om_-k2 ; G sig Om_k2), project on (Om_k ; i Om_-k): (iF.., -iG..)
        return (u*F,-v*G) if pol!='1' else (u*G,v*F)
def run(al,Lam,nk,p,hf,klow,test=False,tol=1e-12):
    t0=time.time(); fe=FE(al,Lam,p,hf); x,wx=Lg.leggauss(nk); lo,hi=np.log(klow*al*al),np.log(Lam)
    ks=np.exp((lo+hi)/2+(hi-lo)/2*x); wk=wx*(hi-lo)/2; S=Src(fe,al,ks); E=S.E
    ne=int(os.environ.get('NE','12')); th,wt=Lg.leggauss(ne); th=(th+1)*np.pi/4; wt=wt*np.pi/4; eta=np.tan(th); we=wt/np.cos(th)**2
    P=np.zeros((2,nk)); Z=np.zeros((2,nk)); Nn=np.zeros((2,nk)); last=[]
    C1,C2=-.5,.5; two=Lam>=E-.02
    def neg(q,z,c=C1): # q (ne,nk) at c+i eta; z>c: sum_{E_n<c} f^2/(E_n-z) = minus the integral; z<c: sum_{E_n>c} f^2/(E_n-z) = plus the integral
        return -(1/np.pi)*np.real((we[:,None]*q/(c+1j*eta[:,None]-z[None])).sum(0))
    if test:            # identity k^2 <a.k^ e^{ikz} phi, (D-E+k)^{-1} a.k^ e^{ikz} phi> = -k + k^2 <e^{ikz}phi,(D-E+k)^{-1}e^{ikz}phi>, from k a_z e^{ikz}phi=[D,e^{ikz}]phi
        worst=0
        for a in (0,1):
            ql=qg=ng=0
            for K in range(1,400):
                add=0
                for kap in (-K,K):
                    fl=S.f(kap,.5,a,'z'); fg=S.f(kap,.5,a,'1'); z=E-ks
                    if fl: b=fe.load(fl[0],SIGN*fl[1])[:,None]; v=fe.quad(kap,z,b)[:,0]; ql=ql+v; add=max(add,abs(v).max())
                    if fg: b=fe.load(*fg)[:,None]; qg=qg+fe.quad(kap,z,b)[:,0]; ng=ng+(fe.w*(fg[0]**2+fg[1]**2)).sum((1,2))
                if K>4 and add<1e-13: break
            worst=max(worst,abs(ng-1).max(),abs(ks**2*ql-(-ks+ks**2*qg)).max())
        print("TEST identity of the longitudinal photon in the radial resolvents: largest defect %.1e"%worst); return worst
    act=np.ones(nk,bool); cnt=np.zeros(nk,int)
    for K in range(1,6000):
        dl=np.zeros(nk)
        for kap in (-K,K):
            lst=[];key=[]
            for a in (0,1):
                for pol,mp in (('+',1.5),('-',-.5)):
                    if abs(mp)>K-.5: continue
                    f=S.f(kap,mp,a,pol)
                    if f is None: continue
                    lst.append(fe.load(*f)); key.append(a); Nn[a]+=(fe.w*(f[0]**2+f[1]**2)).sum((1,2))
            if not lst: continue
            b=np.stack(lst,1)[act]                              # active k only
            nr=len(key); ka=ks[act]; na=len(ka)
            qz=np.concatenate([fe.quad(kap,E-ka[i:i+4],b[i:i+4]) for i in range(0,na,4)])
            bb=b.reshape((1,-1)+b.shape[2:]); q=np.concatenate([fe.quad(kap,C1+1j*eta[i:i+1],bb) for i in range(ne)]).reshape(ne,na,nr)
            q2=np.concatenate([fe.quad(kap,C2+1j*eta[i:i+1],bb) for i in range(ne)]).reshape(ne,na,nr) if two else None; zz=E-ka
            for i,a in enumerate(key):
                n1=neg(q[:,:,i],E-ka); n2=neg(q[:,:,i],E+ka); P[a][act]+=(qz[:,i]-n1) if not two else np.where(zz>0,qz[:,i]-n1,-neg(q2[:,:,i],np.minimum(zz,0),C2)); Z[a][act]+=-n2; dl[act]=np.maximum(dl[act],abs(qz[:,i]))
        cnt=np.where(dl*ks*ks<1e-7*al**4,cnt+1,0); act=act&(cnt<2)
        rss()
        if not act.any(): break
    c=-al/np.pi; dP=c*ks*ks*P; dZ=-c*ks*ks*Z             # integrand per d log k ; Z part enters with the opposite sign
    D=(dP[0]-dP[1])/al**5; DZ=(dZ[0]-dZ[1])/al**5; T=(wk*D).sum(); TZ=(wk*DZ).sum(); lead=np.log(Lam/(klow*al*al))/6/np.pi
    print("VALUE alpha %.6f Lam %.2f nel %d Kmax %d dE2s %.10e dE2p %.10e T %.6f remainder %.6f | negative-energy part of T (not in the model) %.6f"%(al,Lam,fe.nel,K,(wk*dP[0]).sum(),(wk*dP[1]).sum(),T,T-lead,TZ),flush=True)
    print("  6 pi dT/dlog k at k/alpha^2: "+" ".join("%.2e:%.3f"%(k/al**2,6*np.pi*d) for k,d in zip(ks,D)),flush=True)
    return T-lead
if __name__=="__main__":
    ctl="--control" in sys.argv; SIGN=-1 if ctl else 1; args=[a for a in sys.argv[1:] if a!="--control"]; g=os.environ.get
    Lam=float(args[0]) if args else 0.3; al=[float(a) for a in args[1:]] or [0.282843,0.2,0.141421,0.1]
    par=(int(g("P","14")),float(g("HF","1.6")),1.0)
    d=run(0.2,0.3,6,*par,test=True); ok=d<1e-9
    if not ctl:
        rem=[run(a,Lam,int(g("NK","20")),*par) for a in al]; ok=ok and all(abs(r)<0.2 for r in rem)
        print("largest |remainder| %.4f"%max(abs(r) for r in rem))
    print("RESULT "+("ok" if ok else "fail"))
