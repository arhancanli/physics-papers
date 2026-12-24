# The certificate in Python, double precision (Section 10 of the paper): domination on cells, integrals on a torus grid (N=260), margins at the corners of all
# rectangles, and a check that the rectangles are the complete list. usage: cert_python.py ROW [field|product|domination]   (ROW: half, quarter, wide)
import json,resource
import os,sys;HERE=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,HERE)
import numpy as np
from cert1 import *
from make_designs import ROWS,Gf,region
name=sys.argv[1];ctl=sys.argv[2] if len(sys.argv)>2 else ''
spec=ROWS[name];kw=dict(spec['k'])
if ctl=='field': kw['sl']*=100          # ten times the threshold
row=Row(nstar=spec['nstar'],mumax=spec['mumax'],**kw)
data=json.load(open(os.path.join(HERE,'designs_%s.json'%name)))
N=260
class Big:   # torus grid (N points per direction, reduced by symmetry), functions of q and w only
    def __init__(s):
        k=np.arange(N//2+1);p=2*np.pi*k/N;c=np.cos(p);s2=np.sin(p)**2;m1=np.where((k==0)|(2*k==N),1.,2.)/N
        C=[];w=[];W=[]
        for i in k:
            J,K=np.tril_indices(i+1);mult=np.where((i==J)&(J==K),1.,np.where((i==J)|(J==K),3.,6.))
            C.append((c[i]+c[J]+c[K])/3);w.append(s2[i]+s2[J]+s2[K]);W.append(mult*m1[i]*m1[J]*m1[K])
        s.C=np.concatenate(C);del C;s.w=np.concatenate(w);del w;s.W=np.concatenate(W);del W
def aliasing(be,amax):   # |torus sum - integral| <= sum over pairs of |b b'| 6 exp(-kap N) g(i kap), g with the walk expansion of sqrt(M+m0)
    best=np.inf;A=amax+row.m0;x=amax/A
    ks=np.array([k for k,t in BK],float);ts=np.array([t for k,t in BK]);ab=np.abs(be);tot=np.inf
    for kap in np.arange(.05,.215,.005):
        y=x*(2+np.cosh(kap))/3
        if y>=1: continue
        lg=ks*np.log1p((np.cosh(kap)-1)/6)+ts*np.sinh(kap)**2
        v=(ab*np.exp(lg-kap*N/2)).sum()**2*6*3*np.cosh(kap)**2*(2*A)**.5*2/(1-y)**.5
        tot=min(tot,v)
    return tot
def ev(g,al,be):
    n=len(g.w);h=np.empty(n);B=np.empty(n)
    with np.errstate(under='ignore'):
        for a in range(0,n,6000):
            q=(1+g.C[a:a+6000])/2;w=g.w[a:a+6000];lq=np.log(np.maximum(q,1e-300))
            h[a:a+6000]=sum(x*np.exp(k*lq) if k else x*np.ones_like(q) for x,k in zip(al,KS))
            B[a:a+6000]=sum(x*np.exp(k*lq-t*w) if (k or t) else x*np.ones_like(q) for x,(k,t) in zip(be,BK))
    return h,B
def mb(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
m0_=mb();g=Big();print('MB',m0_,mb(),name,ctl,'grid',len(g.w),'H0 %.6g'%row.H0,flush=True)
worst=9.;worstdom=9.;fails=0;nc=0;smin=9.;done=set();amx=0.;rmax=0.
for d in data['designs']:
    c0=Cell(row,d['al'],d['be'],d['eta'],d['L'],(0,0),(.5,.5),lambda m,r:0.);c0.zmax=d['zmax'];c0.a0max=d['a0max'];c0.M2=2*c0.a0max+row.m0
    if ctl=='domination': c0.eta=d['eta']*1.04;c0.eta2=d['eta']*1.10
    dominate(c0,.0007,.005);worstdom=min(worstdom,c0.dom)
    if c0.dom<1e-5: fails+=1
    m1_=mb();h,B=ev(g,d['al'],d['be']);m2_=mb();w,W,C=g.w,g.W,g.C;dot=lambda *f:sum(float(np.prod([x[k:k+8000] for x in f],axis=0).sum()) for k in range(0,len(W),8000))
    alias=aliasing(np.array(d['be']),d['a0max'])+1e-7;amx=max(amx,alias)
    aB=np.abs(B);base=dict(Jph=dot(W,w,B,h)-alias,Japh=dot(W,w,aB,h)*1.001+alias,Jhh=dot(W,w,h,h)+alias,JhhC=dot(W,w,h,h,C),Jh4=dot(W,w,h,h,h,h)+alias,Jh4n=dot(W,h,h,h,h)*1.001+alias);del aB
    Is=Jh0=0.;j1=1/row.m0**.5;j2=4/row.m0;gs=np.argsort(c0.gk)
    for k in range(0,len(W),1500):   # z * int of the smoothing error of the cost (constant part)
        q=(1+C[k:k+1500])/2;w1=w[k:k+1500];lq=np.log(np.maximum(q,1e-300));h2=h[k:k+1500]**2;K=c0.gk[:,None]
        P=np.where(K>0,c0.gg[:,None]*K*np.exp((K-1)*lq),0.);g1=P.sum(0);g2=(P*np.maximum(K-1,0)).sum(0)/np.maximum(q,1e-300);dg=g1*(1+w1)/12;lg=g2*w1/36+g1/2
        Is+=float((W[k:k+1500]*h2*(w1*(lg+2*dg*j1+h2*j2)+(1+w1)*(dg+h2*j1)+1.5*h2)).sum());Jh0+=float((W[k:k+1500]*h2).sum())
    Ix=(1+row.thc)*.25*(row.cs*Is*1.001+4.5*c0.P1**2*Jh0*1.001*c0.mg)+1e-6
    wB2=w*B;wB2*=B;wB2*=W;cs=[]
    for m,rr in d['cells']:
        G=Gf(row,(m[0]+m[1])/2)
        if ctl=='product': G=(lambda m0:(lambda m,r:((6+m0)**2/24+(6+m0)/12*(m-m0)-m*r-row.errE)/6))((m[0]+m[1])/2)
        c=Cell(row,d['al'],d['be'],d['eta'],d['L'],m,rr,G)
        assert c.zmax<=d['zmax']+1e-12 and c.a0max<=d['a0max']+1e-9
        c.a0max=d['a0max'];c.M2=2*c.a0max+row.m0
        zc=(rr[0]+rr[1])/2;mc=(m[0]+m[1])/2;Gc=G(mc,zc);z=1-2*zc
        c.branch=0 if 1-4*zc>=4*Gc-4/3 else 1;ze=(1-4*zc) if c.branch==0 else 4*Gc-4/3
        c.A0=12*Gc-mc*z+row.m0;c.ze0=ze;c.J0=c.J1=c.J2=0.;c.M0min=9.;cs.append(c)
    for k in range(0,len(W),8000):
        C1=C[k:k+8000];f=wB2[k:k+8000];fC=f*C1
        for c in cs:
            M0=c.A0-6*c.ze0*C1;c.M0min=min(c.M0min,M0.min());sq=np.sqrt(M0);c.J0+=float(f@sq);np.divide(1.,sq,out=sq);c.J1+=float(f@sq);c.J2+=float(fC@sq)
    for c in cs:
        c.J0+=alias;c.J1+=alias/row.m0**.5;c.__dict__.update(base)
        s=c.margin(c0.KJ,extra=d['zmax']*Ix);need,ec=c.orderneed();e8=c.L/c.eta2*3*row.E8*c.H0**2/(1-row.f)/(1-row.the)
        sur=s-need-1e-4;rmax=max(rmax,e8);nc+=1;smin=min(smin,s)
        ok=sur>0 and c.sG>0 and c.sZ<0 and c.M0min>.02
        worst=min(worst,sur);fails+=not ok;m,rr=c.mu,c.rho;done.add((round(m[0],6),round(m[1],6),round(rr[0],6),round(rr[1],6)))
    del h,B,wB2
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6>4000: print('STOP memory',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6);sys.exit(3)
worst-=rmax;fails+=not worst>0
allr=region(row,spec);miss=[r for r in allr if (round(r[0][0],6),round(r[0][1],6),round(r[1][0],6),round(r[1][1],6)) not in done]
print('memory after domination %.0f, after ev %.0f'%(m1_,m2_));print('designs',len(data['designs']),'rectangles',nc,'of',len(allr),'missing',len(miss),'min domination %.5f'%worstdom,'min order %.5f'%smin,'min surplus %.5f'%worst,'fails',fails,'aliasing <= %.2g'%amx,'%.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
print('row constants: a %.4g eps %.4g Df %d K1 %d n1 %d m0 %.2f lam %.4g sigma %.4g'%(row.a,row.eps,row.Df,row.K1,row.n1,row.m0,row.lam,row.sig))
print('RESULT',name,ctl,'PASS' if fails==0 and not miss else 'REFUSED','H0 = %.5g min(g^2,1)'%row.H0)
