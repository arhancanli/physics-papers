# Program 2, three-body part: from single values of q to all q. Linear interpolation in E=2q^2/3 at fixed a (no rescaling):
#  -X_E <= (1-t)(-X_1)+t(-X_2) + (dE^2/8) |2 G G/T^3| ; (1-t)M_1+tM_2 <= (1+epsM) M_q pointwise. ratio(q) <= max(r1,r2)(1+epsM)+epsX
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, time
np.seterr(over='ignore',invalid='ignore')
from p2_point import *
FC=np.unique(np.concatenate([-1+np.array([0,.0005,.001,.002,.003,.0045,.006,.008,.0105,.0135,.017,.021,.026,.032,.039,.047,.056,.067,.08,.095,.112,.132,.155,.18,.21,.245,.285,.33,.38,.44,.51,.59,.68,.78,.9,1.02,1.15,1.3,1.45,1.6,1.75,1.88,2.])]))
def distI(s1,s2,a1,a2): return np.maximum(0,np.maximum(a1-s2,s1-a2))
def mlow(q1,q2,a1,a2,c1,c2,full=False): # M/... lower bounds for all q in [q1,q2]: returns S_low (matrix), w_low
    s1,s2=2*q1/3,2*q2/3; H=Hmat(.75*a2**2+2*q2**2/3); A1,C1=np.meshgrid(a1,c1,indexing='ij'); A2,C2=np.meshgrid(a2,c2,indexing='ij')
    p=(distI(s1,s2,A1,A2)**2+2*A1*s1*(1+C1))/2; S=D0+p[...,None,None]*H[:,None]; y=distI(q1/3,q2/3,A1,A2)**2+2*A1*q1/3*(1-C2); w=1.5-1/(1+y/q2**2); return S,w,p,H
def rmsweights(q1,q2,e,nsub=2):
    f=np.concatenate([np.linspace(a,b,nsub+1)[:-1] for a,b in zip(e[:-1],e[1:])]+[[e[-1]]]); S,w,_,_=mlow(q1,q2,f[:-1],f[1:],FC[:-1],FC[1:]); m=diaglow(S)*w[...,None]/4; r=np.sqrt((((1/m)**2)*(np.diff(FC)/2)[None,:,None]).sum(1)); return r.reshape(len(e)-1,nsub,NT).max(1)
def rgrid(s,top=2.4): return np.unique(np.concatenate([np.linspace(0,top*s,int(25*top/2.4)+1),top*s*1.12**np.arange(0,int(np.log(max(1,1.6/(top*s)))/np.log(1.12))+1),np.arange(max(top*s,1.6),32,.2),32*1.06**np.arange(0,14)]))
def hsnorm(e,W,Emin,fac=None,mask=None): # weighted HS norm of G G/T * fac(T0 low): realband with extra factor through modified weights is not possible, so own loop
    w3=(e[1:]**3-e[:-1]**3)/3; v=0; n0=len(e)-1
    for i in range(n0):
        a1,a2=np.full(n0-i,e[i]),np.full(n0-i,e[i+1]); b1,b2=e[i:-1],e[i+1:]; sym=np.where(np.arange(n0-i)==0,1.,2.)
        if mask is not None: sym=sym*mask(e[i+1],b2)
        for x1,x2 in zip(XF[:-1],XF[1:]):
            T0=np.maximum(0,np.maximum(a1-b2,b1-a2))**2+a1*b1*(2+x1); T0=np.maximum(T0,.75*a1**2); T0=np.maximum(T0,.75*b1**2); f=fac(T0) if fac else 1/(T0+Emin)
            z=rhoR(0,np.sqrt(lowq(b1,b2,a1/2,a2/2,x1)),np.sqrt(upq(b2,a2/2,b1,a1/2,x2)),W[i][None,:])*rhoR(0,np.sqrt(lowq(a1,a2,b1/2,b2/2,x1)),np.sqrt(upq(a2,b2/2,a1,b1/2,x2)),W[i:])
            v+=4*pi*pi*(z*f*f*w3[i]*w3[i:]*sym).sum()*(x2-x1)
    return sqrt(v)
def epsX(q1,q2): E1,E2=2*q1*q1/3,2*q2*q2/3; e=rgrid(2*q1/3); return (E2-E1)**2/8*hsnorm(e,rmsweights(q1,q2,e),E1,lambda T:2/(T+E1)**3)
def epsM(q1,q2): # sup over a, direction and q' in [q1,q2] of (dE^2/8) (d^2 M/dE^2)_+ M_q^{-1}
    E1,E2=2*q1*q1/3,2*q2*q2/3; s1,s2=2*q1/3,2*q2/3; a=np.unique(np.concatenate([np.linspace(0,.6*s1,40),np.linspace(.6*s1,1.5*s2,160),1.5*s2*1.03**np.arange(0,240)])); a1,a2=a[:-1],a[1:]; c1,c2=FC[:-1],FC[1:]; S,w,p,H=mlow(q1,q2,a1,a2,c1,c2); A1,C1=np.meshgrid(a1,c1,indexing='ij'); A2,C2=np.meshgrid(a2,c2,indexing='ij')
    kr=((.75*a2**2+E2)/(.75*a1**2+E1))[:,None]  # H at any q', a in the box <= kr * H_low
    ek=(E2/(.75*a1**2+E1))[:,None]; ek=np.minimum(ek,1.) if E2/E1<1.0001 else ek
    ac1=np.where(C1>=0,A1,A2)*C1; ac2=np.where(C2>=0,A2,A1)*C2 # range of a c
    acs1=np.where(ac1>=0,s1,s2)*ac1; acs2=np.where(ac2>=0,s2,s1)*ac2; Aup=(np.maximum((A2-s1)**2,(A1-s2)**2)+2*A2*s2*(1+C2))/2; t1=acs1+s1*s1; t2=acs2+s2*s2 # range of a c sigma+sigma^2
    chi=np.maximum(np.linalg.eigvalsh(np.linalg.inv(np.linalg.cholesky(S))@H[:,None]@np.swapaxes(np.linalg.inv(np.linalg.cholesky(S)),-1,-2))[...,-1],0)
    Spp=(np.maximum(-acs1,0)/4+np.maximum(-t1,0)*ek+2*Aup*ek**2)*kr*chi; Sp=(.5*np.maximum(abs(t1),abs(t2))+Aup*ek)*kr*chi; Sup=1+np.maximum(Aup*kr-p,0)*chi
    al1,al2=A1/q2,A2/q1; y=distI(q1/3,q2/3,A1,A2)**2+2*A1*q1/3*(1-C2); v=y/q2**2; wu=1.5; v1=np.maximum(abs(-al2**2+np.minimum(al1*C1,al2*C1)/3),abs(-al1**2+al2*np.maximum(C2,0)/3)); v2=np.maximum(2*al2**2-np.minimum(al1*C1,al2*C1)/2,0)
    wup=np.minimum(1.5,1.5-1/(1+((A2+q2/3)**2-0)/q1**2)); r=(v2/(1+v)**2*Sup+2*v1/(1+v)**2*Sp+wup*Spp)/w; i=np.unravel_index(r.argmax(),r.shape); return (E2/E1-1)**2/8*r.max(),(a1[i[0]]/s1,c1[i[1]])
def below(q0,rc):
    """all q in [0,q0] from the certificate r0 at q0: ratio <= r0 f + inner + outer + strip, s=2 q0/3.  -X_q = -(1-P)X_q0(1-P) - [rest of X_q0, a or b < q0/3: strip] - (X_q-X_q0) [inner: both radii below rc, |difference|<=GG/T0; outer: GG E0/(T0(T0+E0))]; P = projection on a<q0/3 (there w_q0/w_q can be 1.12).
    M_q0<=f M_q for a>=q0/3=s/2: w increases with a/q>=1/3; H decreases in E, so S_q0-S_q<=(P_q0^2-P_q^2)_+/2 H(.75a^2)<=(as+s^2/2)H(.75a^2), and t H(t)=D(t^.5)-D(0)<=C t^.5 with C=(pi/2) sup_k tr g g^T: S_q0-S_q<=(2/sqrt 3)C(s+s^2/2a)<=(4/sqrt 3)C s; S_q>=d=lowest eigenvalue of D(0)."""
    E0=2*q0*q0/3; e=np.unique(np.concatenate([[0],rc*np.geomspace(.01,1,30),rc*1.1**np.arange(0,int(np.log(1.6/rc)/np.log(1.1))+1),np.arange(1.6,32,.2),32*1.06**np.arange(0,14)])); a1,a2=e[:-1],e[1:]; s=2*q0/3
    H=Hmat(.75*a2**2+E0); pl=np.maximum(0,a1-s)**2/2; S=D0+pl[:,None,None]*H; u=1/(1+np.maximum(0,a1/q0-1/3)**2); W=4/((1.5-u)[:,None]*diaglow(S)); w3=(a2**3-a1**3)/3; da=a2-a1; tot=[0.,0.]; n0=len(da); ast=np.linspace(0,q0/3,9); st_=0.
    for x1_,x2_ in zip(ast[:-1],ast[1:]): # strip a<q0/3, all b, weights valid for all q<=q0, a^2b^2/T0^2<=min(1,...)
        for x1,x2 in zip(XF[:-1],XF[1:]):
            A1,A2=np.full(n0,x1_),np.full(n0,x2_); T0=np.maximum(np.maximum(0,np.maximum(A1-a2,a1-A2))**2+A1*a1*(2+x1),(A1**2+a1**2)/2); mea=np.minimum((x2_**3-x1_**3)/3*w3/np.maximum(T0,1e-300)**2,(x2_-x1_)*da)
            z=rhoR(0,np.sqrt(lowq(a1,a2,A1/2,A2/2,x1)),np.sqrt(upq(a2,A2/2,a1,A1/2,x2)),W[0][None,:])*rhoR(0,np.sqrt(lowq(A1,A2,a1/2,a2/2,x1)),np.sqrt(upq(A2,a2/2,A1,a1/2,x2)),W); st_+=2*4*pi*pi*(z*mea).sum()*(x2-x1)
    for i in range(n0):
        b1,b2=a1[i:],a2[i:]; A1,A2=np.full(n0-i,a1[i]),np.full(n0-i,a2[i]); sym=np.where(np.arange(n0-i)==0,1.,2.); inn=a2[i]<=rc*(1+1e-9)
        for x1,x2 in zip(XF[:-1],XF[1:]):
            T0=np.maximum(np.maximum(0,np.maximum(A1-b2,b1-A2))**2+A1*b1*(2+x1),(A1**2+b1**2)/2); mea=np.minimum(w3[i]*w3[i:]/np.maximum(T0,1e-300)**2,da[i]*da[i:]) # a^2 b^2/T^2<=1
            if not inn: mea=w3[i]*w3[i:]*(E0/(T0*(T0+E0)))**2
            z=rhoR(0,np.sqrt(lowq(b1,b2,A1/2,A2/2,x1)),np.sqrt(upq(b2,A2/2,b1,A1/2,x2)),W[i][None,:])*rhoR(0,np.sqrt(lowq(A1,A2,b1/2,b2/2,x1)),np.sqrt(upq(A2,b2/2,A1,b1/2,x2)),W[i:]); tot[0 if inn else 1]+=4*pi*pi*(z*mea*sym).sum()*(x2-x1)
    C=pi/2*max(sum(LV[0,0,t].max()/MULT[t] for t in g) for g in GRP); fac=1+4/sqrt(3)*C*s/np.linalg.eigvalsh(D0)[0]
    return fac,sqrt(tot[0]),sqrt(tot[1]),sqrt(st_)
def qgrid():
    q=1e-4; Q=[q]
    while q<32: f=1.25 if q<.004 else 1.17 if q<.02 else 1.15 if q<.1 else 1.13 if q<.3 else 1.1 if q<10 else 1.12; q=min(32.,float('%.6g'%(q*f))); q=32. if q>31 else q; Q.append(q)
    return Q
def opts(q): # parameters of the certificate at one value of q
    return dict(tol=.008,R=25.,Jc=11,Js=17,fa=.35) if q<.0003 else dict(tol=.015,R=22.,wmax=2.5,Jc=11,Js=17,fa=.35) if q<.1 else dict(tol=.008,R=24.,Jc=11,Js=19,fa=.35) if q<.4 else dict(tol=.005,R=25.,Jc=13,Js=21,fa=.3) if q<4 else dict(tol=.008,R=24.,Jc=11,Js=19,fa=.35)
if __name__=='__main__':
    t0=time.time()
    if sys.argv[1]=='point': i=int(sys.argv[2]); q=qgrid()[i]; print('point',i,q,opts(q)); run(q,gbmax=3.8,**opts(q))
    if sys.argv[1]=='grid':
        Q=qgrid(); o=[(epsX(a,b),epsM(a,b)[0]) for a,b in zip(Q[:-1],Q[1:])]; [print('EPS',i,Q[i],Q[i+1],'%.4f %.4f'%x) for i,x in enumerate(o)]; print('RESULT EPS',len(o),'intervals, largest %.4f %.4f'%tuple(np.max(o,0)),'t %.0f MB %.0f'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
    if sys.argv[1]=='pair':
        q1,q2=float(sys.argv[2]),float(sys.argv[3]); a,b=epsX(q1,q2),epsM(q1,q2); print('RESULT Q',q1,q2,'epsX %.4f epsM %.4f at a/s=%.2f c=%.3f'%(a,b[0],*b[1]),'t %.0f'%(time.time()-t0),flush=True)
    if sys.argv[1]=='below': q0,rc=float(sys.argv[2]),float(sys.argv[3]); print('RESULT BELOW',q0,rc,'factor %.5f inner %.4f outer %.4f strip %.4f'%below(q0,rc),'t %.0f'%(time.time()-t0),flush=True)
    if sys.argv[1]=='above': print('RESULT ABOVE',sys.argv[2],'HS bound %.4f'%bigq(float(sys.argv[2])),'t %.0f'%(time.time()-t0),flush=True)
