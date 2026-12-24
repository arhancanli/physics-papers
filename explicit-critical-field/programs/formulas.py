# The formulas of Sections 10 to 12 exactly as they are printed in the paper, evaluated in floating point: (1) the domination (10.9) at sample momenta for all designs,
# (2) the bound for the order and the surplus in (11.2) for all rectangles of the row "half" and of six designs of each other row. No part of the proof: sample points and
# plain sums. It tests that the printed formulas are the ones of the certificate. Written separately from the other programs. About three minutes, about 220 MB.
import os,sys,resource
import numpy as np
from math import pi,sqrt,exp
H=os.path.dirname(os.path.abspath(__file__));rng=np.random.default_rng(23);ok=[]
def rep(name,val,good,ctl=False): ok.append(bool(good)!=ctl);print(('control: ' if ctl else '')+name,'%.5g'%val,'holds' if good else 'fails',flush=True)
a=14000.;s,f0,m0,tc,tz,t4,tau,rh,i0=.1,.2,.3,.02,.003,.0005,80.,130,69;Th=pi/2/a
def read(name):
    t=iter(open(os.path.join(H,'designs_%s.txt'%name)).read().split());g=lambda n:np.array([float(next(t)) for _ in range(n)])
    row=g(10);tr=[g(3) for _ in range(int(next(t)))];ks=g(int(next(t)));n=int(next(t));kt=g(2*n).reshape(-1,2);D=[]
    for _ in range(int(next(t))):
        e=g(4);nc=int(next(t));al=g(len(ks));b=g(n);D.append((e,al,b,g(4*nc).reshape(-1,4)))
    return row,tr,ks,kt,D
def torus(N):
    i=np.arange(N//2+1);c=np.cos(2*pi*i/N);q=np.sin(2*pi*i/N)**2;m=np.where((i==0)|(2*i==N),1.,2.)/N
    for x in i:
        J,K=np.tril_indices(x+1);mu=np.where((x==J)&(J==K),1.,np.where((x==J)|(J==K),3.,6.));yield (c[x]+c[J]+c[K])/3,q[x]+q[J]+q[K],mu*m[x]*m[J]*m[K]
class Design:
    def __init__(o,row,ks,kt,d,factor=1.):
        (_,ls,l,Df,K1,ns,mumax)=row[:7];(o.eta,o.La,o.am,o.zm),o.al,o.b,o.R=d;o.ks,o.k,o.t=ks,kt[:,0],kt[:,1];ls=ls*factor;o.l=l;o.Df=Df
        o.mp=2.1*a+2*l+3;o.eps=sqrt(27*20*o.mp**2*ls/4/f0);o.e=sqrt(3)*Th/2*(1+1/a)+o.eps/2;o.kap=ns/2*(1-ns/2);o.v=(Df/2)**3;o.Dr=Df+2+2*rh
        o.lam=sqrt(ls*.95*.449)/.025;o.e1=1/K1+11/K1**2+45/K1**3+t4+1e-5;o.eta2=1.1*o.eta;o.cs=1.15/4*max(o.eta-2/3+.014,0);o.T6=min(13200/o.La,120000.);o.hb=o.al.sum()*m0**-.25;o.c_s=pi**2/2/Df**2
        nt=2.1*a+o.Dr+2;o.ex=3*1.03*27*(2*nt+1)**3*o.Dr**3*K1*ls/4/a**3*o.La*o.hb**2/o.eta2
        o.C7=288*o.hb**6/K1**2/o.v/t4+613*o.hb**6*(o.Dr+2)**3/K1/o.v**2+4/sqrt(K1*o.hb**2*o.v)+1e-6
        o.n=.5*sqrt((12+mumax)/o.kap/(1-s))*1.02*3/2/pi**2/l;o.el=.5*(Th*sqrt(1.5*l)+o.eps*sqrt(l/6))**2
        def ser(p,n):   # sum, second and fourth moment of the absolute coefficients of (alpha_max+m0)^p (1-x)^p
            A=o.am+m0;x=o.am/A;b=1.;c=[1.]
            for i in range(1,n+1): b*=(i-1-p)/i;c.append(abs(b)*x**i)
            c=np.array(c);i=np.arange(n+1.);return c.sum()*A**p,(c*i*i).sum()/c.sum(),(c*i**4).sum()/c.sum()
        def mom(k,t,m):  # fourth moment root: q^k exp(-t w), one step, power of M
            x,y=k/2+6*t,k/2+5*k*(k-1)*(k>1)/12+24*t+60*t*t+18*k*t;x,y=x+1,y+1+6*x;return (y+m[2]+6*x*m[1])**.25
        rest=lambda r:(pi/Df)**3*(r**3+.9*r)/3/pi+(pi/Df)**4*r**4/6
        A,B,C=ser(.25,4000),ser(.5,4000),ser(-.25,i0);o.mPsi=A[0]*rest(mom(o.k,o.t,A));kk=np.add.outer(ks,ks).ravel();o.gk,inv=np.unique(kk,return_inverse=True);o.gc=np.bincount(inv.ravel(),np.outer(o.al,o.al).ravel());o.mg=B[0]*rest(mom(o.gk,0*o.gk,B))
        x=o.am/(o.am+m0);b=1.;o.eP=0.
        for i in range(1,5000):
            b*=(i-.75)/i;o.eP+=2**.25*b*x**i*(i>i0)
        o.rb=o.c_s*(sqrt(235/2)+sqrt(C[1])+1)**2*o.hb
    def pw(o,q,k): return np.where(k[:,None]>=0,np.exp(np.maximum(k,0)[:,None]*np.log(np.maximum(q,1e-300))),0.)
    def F(o,Cp,w):
        q=(1+Cp)/2;z=o.zm;sw=np.sqrt(w);k,t,b=o.k[:,None],o.t[:,None],o.b[:,None];E=np.exp(-t*w);Q0,Q1,Q2=o.pw(q,o.k)*E,o.pw(q,o.k-1)*E,o.pw(q,o.k-2)*E
        h1=o.al@o.pw(q,o.ks);P,Pq,Pw=(b*Q0).sum(0),(b*k*Q1).sum(0),-(b*t*Q0).sum(0);Pqq,Pqw,Pww=(b*k*(k-1)*Q2).sum(0),-(b*k*t*Q1).sum(0),(b*t*t*Q0).sum(0);A=np.abs
        p1=sw/6*A(Pq)+2*sw*A(Pw);p2=w/36*A(Pqq)+2*w/3*A(Pqw)+4*w*A(Pww)+.5*A(Pq)+6*A(Pw);f1=p1+A(P)/2/sqrt(m0);f2=p2+p1/sqrt(m0)+9*A(P)/4/m0
        gk=o.gk[:,None];gc=o.gc[:,None];G0,G1,G2=o.pw(q,o.gk),o.pw(q,o.gk-1),o.pw(q,o.gk-2);g,gq,gqq=(gc*G0).sum(0),(gc*gk*G1).sum(0),(gc*gk*(gk-1)*G2).sum(0);g1=sw/6*gq;g2=w/36*gqq+.5*gq;h1_=g1+g/sqrt(m0);h2_=g2+2*g1/sqrt(m0)+4*g/m0
        bp=np.arccos(np.clip(Cp,-1,1));s1=(2*o.am+m0)**.25
        def direct(k,g0,first,second,p,c1,c2):   # (10.8) for one term; first and second derivatives of the term
            best=np.inf*np.ones_like(g0)
            for fr in (.1,.2,.35):
                k0=fr*bp;tail=np.where(k0*o.Df>20*pi,3*(10.1/np.maximum(o.Df*k0,1e-9)**3+57/o.Df**3),1.);best=np.minimum(best,np.exp(k*np.log(1-(1-np.cos(bp-k0))/6))+np.minimum(tail,1.))
            return p*(best+g0)+o.c_s*p*(second+2*c1*first+c2*g0+2*(first+c1*g0)+g0)
        dP=direct(k,Q0,k*Q1*sw/6+2*t*Q0*sw,k*(k-1)*Q2*w/36+2*w/3*k*t*Q1+4*w*t*t*Q0+.5*k*Q1+6*t*Q0,s1,.5/sqrt(m0),2.25/m0);rP=(A(b)*np.minimum(o.mPsi[:,None],dP)).sum(0)
        dG=direct(gk,G0,gk*G1*sw/6,gk*(gk-1)*G2*w/36+.5*gk*G1,s1**2,1/sqrt(m0),4/m0);rg=(gc*np.minimum(o.mg[:,None],dG)).sum(0);m=m0**-.25
        br=o.c_s*(w*h2_+2*sw*h1_+1.5*g)+4.5*m*m*rg;kf=2*h1*(sw*A(P)+o.c_s*(sw*f2+sw*A(P)+2*f1))+4*m*h1*rP+z*m*m*h1**2*sw+4.5*z*m*h1*o.rb
        R=[2*h1*o.c_s*(w*f2+w*A(P)+2*sw*f1)+2*m*h1*np.sqrt(3*w)*rP,9*z*m*h1*o.rb,(o.e1*z+tz)*m*m*h1**2*w,3*(1+1/tz)*o.e**2*m*h1*o.hb,(1+tc)/4*h1**2*br,13.5*(1+1/tc)*o.e**2*m*m*h1**2*o.hb**2,kf**2/2/o.T6]
        return 2*h1*w*(P-o.eP*A(P))-(1+tc)/4*h1**4*w-sum(R),kf,h1,P,R[4]
    def gap(o,Cp,w,shift=0.): return o.La*o.F(Cp,w)[0]-(o.eta+shift-(1-Cp)-o.eta2*((1+Cp)/2)**(2*o.l)-o.cs*6*(1-Cp)*np.exp(-tau*w))
    def order(o,tr,rects,N=300):
        X=[]
        for mu1,mu2,r1,r2 in rects:
            mc,rc=(mu1+mu2)/2,(r1+r2)/2;p=max(tr,key=lambda t:t[1]+mc*t[2]);G=lambda m,r,p=p:(p[1]+m*p[2]-m*r-55/a-o.eps**2/2)/6;br=1-4*rc<4*G(mc,rc)-4/3
            z_=lambda m,r,G=G,br=br:(4*G(m,r)-4/3 if br else 1-4*r);X.append([mu1,mu2,r1,r2,G,z_,12*G(mc,rc)-mc*(1-2*rc)+m0,z_(mc,rc),0.,0.,0.])
        J=dict.fromkeys(('ph','aph','hh','hhC','h4w','h4','I5'),0.);ksup=0;W0=0.
        for C,w,W in torus(N):
            for u in range(0,len(C),4000):
                c,ww,g=C[u:u+4000],w[u:u+4000],W[u:u+4000];_,kf,h,P,R5=o.F(c,ww);ksup=max(ksup,kf.max());x=g*ww
                J['ph']+=(x*h*P).sum();J['aph']+=(x*h*abs(P)).sum();J['hh']+=(x*h*h).sum();J['hhC']+=(x*h*h*c).sum();J['h4w']+=(x*h**4).sum();J['h4']+=(g*h**4).sum();J['I5']+=(g*R5).sum()
                for y in X: M=np.sqrt(y[6]-6*y[7]*c);v=x*P*P;y[8]+=(v*M).sum();y[9]+=(v/M).sum();y[10]+=(v*c/M).sum()
        th=np.exp(-tau*np.sin(pi*(np.arange(4096)+.5)/4096)**2).mean()**3;RX=1.03*.5*sqrt(6*o.am/o.kap)*th+3.5*o.e+1e-5;e2=o.e**2;z=o.zm;M2=2*o.am+m0
        C4=1.5*(1+1/tz)*(1+e2)*2*e2*o.hb**2;C5=.375*(1+1/tc)*(36*e2*z/m0*J['h4']+4*e2*o.al.sum()**4*(1+1.8*pi/o.Df/sqrt(m0))+144*e2**2*o.hb**4);C6=(o.T6+ksup/2)*2*e2;best=9.
        for mu1,mu2,r1,r2,G,z_,A,Z,I0,I1,I2 in X:
            for m in (mu1,mu2):
                for r in (r1,r2):
                    zz=1-2*r;g=G(m,r);al=12*g-m*zz;ze=z_(m,r);mean=(al+m0)*J['hh']-6*ze*J['hhC'];ch=((M2*J['hh']-mean)/sqrt(m0)+(mean-m0*J['hh'])/sqrt(M2))/(M2-m0)
                    t2=(I0+(al+m0)*I1-6*ze*I2)/2-zz*J['ph']+zz*o.eP*J['aph']+z*z/4*ch;B=.75*g+t2/(1-o.e1)+(1+tc)*zz/4*J['h4w']+zz*J['I5']+C4+C5+C6+o.C7
                    best=min(best,(o.eta*r-(r-g)-.29*o.eps-Th**2/4-o.La*B-o.cs*RX*(o.cs>0))/o.eta2)
        return best,best-((o.n+1e-6)/(1-f0)+10*o.el)/.9-o.ex/.9/(1-f0)-1e-4
def sample(n):
    p=rng.uniform(-pi,pi,(3,n))*np.exp(rng.uniform(np.log(1e-4),0,n));k=rng.integers(0,4,n);p[0]+=pi*(k==1);p[0]+=pi*(k==2);p[1]+=pi*(k==2);return np.cos(p).mean(0),(np.sin(p)**2).sum(0)
for name in ('half','quarter','wide'):
    row,tr,ks,kt,D=read(name);w0=w1=9.;Cs,ws=sample(4000)
    for d in D:
        o=Design(row,ks,kt,d);w0=min(w0,(o.gap(Cs,ws)/o.La).min());w1=min(w1,o.gap(Cs,ws,.006).min())
    rep('(10.9) as printed, %s, %d designs, least difference divided by Lambda'%(name,len(D)),w0,w0>0);rep('(10.9) with eta larger by .006 on the right, '+name,w1,w1>0,True)
    sel=range(len(D)) if name=='half' else sorted(rng.choice(len(D),6,replace=False));bo=bs=9.;cnt=worst=0
    for i in sel:
        o=Design(row,ks,kt,D[i]);R=o.R if len(o.R)<=12 else o.R[np.linspace(0,len(o.R)-1,12).astype(int)];x,y=o.order(tr,R);worst=i if y<bs else worst;bo,bs=min(bo,x),min(bs,y);cnt+=len(R)
    print('%s: %d rectangles, least order %.5f'%(name,cnt,bo));rep('(11.2) as printed, %s, least surplus'%name,bs,bs>0)
    if name=='half': half=bo;o=Design(row,ks,kt,D[worst],1.6);y=o.order(tr,o.R)[1];rep('(11.2) with 1.6 times lambda sigma_m, the hardest design of the row half',y,y>0,True)
rep('least order of the row half against Table 3, difference',half-.0052,abs(half-.0052)<5e-4)
print('all as expected' if all(ok) else 'PROBLEM',len(ok),'%.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
