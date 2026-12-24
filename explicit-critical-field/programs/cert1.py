# used by cert_python.py: checks designs (designs_ROW.json): (a) pointwise domination on cells in (u,w), u=1-q; (b) integrals on the torus grid; (c) margins at the corners of rectangles
import numpy as np,json
import os,sys;HERE=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,HERE)
from budget import *
KSa=np.array(KS,float);BKk=np.array([k for k,t in BK],float);BKt=np.array([t for k,t in BK],float)
def series(R,amax,power,I):   # abs norm and moments of (1-x)^power times (alpha+m0)^power, x_max=alpha/(alpha+m0), steps of length 1
    A=amax+R.m0;x=amax/A;b=1.;s0=1.;m=[0.,0.,0.]
    n=4000 if I is None else I
    for i in range(1,n+1):
        b*=(i-1-power)/i
        t=abs(b)*x**i;s0+=t
        m[0]+=t*i*i;m[1]+=t*i**4
    return s0*A**power,(m[0]/s0)**.5,(m[1]/s0)**.25      # norm, rho2, rho4
def rho4(k,t): # (E|y|^4)^(1/4) upper bound for q^k e^{-t w}: independent sums, Minkowski in L4
    return mom(k,t)[1]**.25
def mom(k,t):  # E|y|^2, E|y|^4 of q^k e^{-t w}
    return addm((k/2,k/2+k*np.maximum(k-1,0)*5/12),(6*t,60*t*t+24*t))
def addm(x,y): # independent symmetric: |y1+y2|^4 <= a4+b4+6 a2 b2
    return x[0]+y[0],x[1]+y[1]+6*x[0]*y[0]
def cells(fu,umin=1e-7):
    e=[0.,umin]
    while e[-1]<1: e.append(min(1.,e[-1]+fu*(e[-1]+1.5e-5)))
    return np.array(e)
def wlo(u):
    S=3-6*u
    return np.where(u<=1/3,1-(S-2)**2,np.where(u<=2/3,1-S*S,1-(S+2)**2))
def whi(u): return 12*u*(1-u)
def dominate(c,fu=.0008,fw=.006,pts=None):
    """returns min over cells of [F - (eta-omega-eta2 c^2-cE E r)/Lambda] lower bound, and sup of 2 h |psi|"""
    R=c.R;L=c.L;al=c.al;be=c.be;z=c.zmax;m0=R.m0;P1=c.P1;H0=c.H0;e=R.epsS
    amax=c.a0max;nq,r2q,r4q=series(R,amax,.25,None);nh,r2h,r4h=series(R,amax,.5,None);np_,r2p,_=series(R,amax,-.25,R.IM)
    # truncation of h: relative error eP of P against (M+m0)^(-1/4)
    x=amax/(amax+m0);tail=0.;b=1.
    for i in range(1,6000):
        b*=(i-1+.25)/i
        if i>R.IM: tail+=b*x**i
    eP=tail*(2*(amax+m0)/(amax+m0))**.25;R.eP=max(eP,1e-9)
    r2H=(KS[-1]/2)**.5+r2p
    crude=4.5*R.cs*(r2H+1)**2*H0
    sup4=(2*amax+m0)**.25;g1=.5/m0**.5;g2=2.25/m0
    pD=pi/R.Df
    r4=addm(addm(mom(BKk,BKt),(1.,1.)),(r2q**2,r4q**4))[1]**.25;momB=nq*(pD**3*(r4**3+.9*r4)/(3*pi)+pD**4*r4**4/6)
    ga={}
    for i,k1 in enumerate(KS):
        for j,k2 in enumerate(KS): ga[k1+k2]=ga.get(k1+k2,0)+al[i]*al[j]
    gk=np.array(list(ga));gg=np.array([ga[k] for k in ga])
    r4g=addm(addm(mom(gk,0*gk),(1.,1.)),(r2h**2,r4h**4))[1]**.25;momG=nh*(pD**3*(r4g**3+.9*r4g)/(3*pi)+pD**4*r4g**4/6)
    c.mg=float((gg*momG).sum());c.gk=gk;c.gg=gg
    ue=cells(fu);worst=9e9;KJ=0.;nc=0;arg=None
    def chunks(m=12,B=900):
        for s0 in range(0,len(ue)-1,m):
            A=[]
            for u1,u2 in zip(ue[s0:s0+m],ue[s0+1:s0+m+1]):
                lo=max(0.,float(min(wlo(np.array([u1,u2])))));hi=3. if u1<=.5<=u2 else float(max(whi(np.array([u1,u2]))))
                if u1<1/3<u2 or u1<2/3<u2: lo=0.
                w0=.003;n=1 if hi<=0 else max(1,int(np.ceil(np.log((hi+w0)/(lo+w0))/fw)))
                t=np.exp(np.linspace(np.log(lo+w0),np.log(hi+w0),n+1))-w0;t[0]=lo;t[-1]=hi
                A.append(np.array([np.full(n,u1),np.full(n,u2),t[:-1],t[1:]]))
            A=np.hstack(A)
            for k in range(0,A.shape[1],B): yield A[:,k:k+B]
    vals=[]
    for u1,u2,w1,w2 in (chunks() if pts is None else [x[:,k:k+900] for x in [pts] for k in range(0,pts.shape[1],900)]):
        nc+=len(u1)
        q1,q2=1-u2,1-u1;qc=(q1+q2)/2;wc=(w1+w2)/2;dq=(q2-q1)/2;dw=(w2-w1)/2
        with np.errstate(all='ignore'):
            pw=lambda q,k: np.where(k==0,1.,np.exp(k*np.log(np.maximum(q,1e-300))))
            h_lo=sum(a*pw(q1,k) for a,k in zip(al,KS));h_hi=sum(a*pw(q2,k) for a,k in zip(al,KS))
            K=BKk[:,None];T=BKt[:,None];bb=be[:,None]
            gc=pw(qc,K)*np.exp(-T*wc);gh=pw(q2,K)*np.exp(-T*w1)
            iq=1/np.maximum(qc,1e-300);iqh=1/np.maximum(q2,1e-300)
            Bc=(bb*gc).sum(0);Bq=(bb*gc*K).sum(0)*iq;Bw=-(bb*gc*T).sum(0)
            ab=np.abs(bb)*gh
            # second derivatives: q^(k-2) at the upper end (k>=2), abs sums
            Sqq=(ab*K*np.maximum(K-1,0)).sum(0)*iqh**2;Sqw=(ab*K*T).sum(0)*iqh;Sww=(ab*T*T).sum(0)
            rad=np.abs(Bq)*dq+np.abs(Bw)*dw+.5*(Sqq*dq**2+2*Sqw*dq*dw+Sww*dw**2)
            Blo=Bc-rad;Bab=np.abs(Bc)+rad
            # derivative sizes, signed at the centre plus abs second/third order allowance
            Bqa=np.abs(Bq)+Sqq*dq+Sqw*dw;Bwa=np.abs(Bw)+Sqw*dq+Sww*dw
            Bqq=np.abs((bb*gc*K*(K-1)).sum(0))*iq**2+(ab*K**3).sum(0)*iqh**3*dq+(ab*K**2*T).sum(0)*iqh**2*dw
            Bqw=np.abs((bb*gc*K*T).sum(0))*iq+(ab*K**2*T).sum(0)*iqh**2*dq+(ab*K*T*T).sum(0)*iqh*dw
            Bww=np.abs((bb*gc*T*T).sum(0))+(ab*K*T*T).sum(0)*iqh*dq+(ab*T**3).sum(0)*dw
            sw=np.sqrt(w2)
            gB=Bqa*sw/6+Bwa*2*sw
            lB=Bqq*w2/36+2*Bqw*w2/3+Bww*4*w2+Bqa*.5+Bwa*6
            gP=gB+Bab*g1;lP=lB+2*gB*g1+Bab*g2
            # remainder: min of the moment bound and the direct bound
            ell=np.arccos(np.clip(1-2*u1,-1,1));sh=[]
            for fr in (.15,.25,.4):
                kap=fr*ell;ok=kap*R.Df>20*pi
                sh.append((1-(1-np.cos(ell-kap))/6,np.where(ok,3*(10.1/np.maximum(R.Df*kap,1e-9)**3+57/R.Df**3),1.)))
            near=lambda k:np.minimum.reduce([pw(qn,k)+np.minimum(tl,1.) for qn,tl in sh])
            lt=(K**2*w2/36*iqh**2+K*T*w2*2/3*iqh+4*T*T*w2+K*.5*iqh+6*T)
            direct=sup4*(near(K)+gh)+R.cs*sup4*3*gh*(lt+2*(K*iqh/6+2*T)*sw*g1+g2+1+2*(K*iqh/6+2*T)*sw)
            Rpsi=(np.abs(bb)*np.minimum(momB[:,None],direct)).sum(0)
            hp=h_hi*P1
            ea=2*h_hi*R.cs*(w2*lP+w2*Bab+2*sw*gP)+2*hp*np.sqrt(3*w2)*Rpsi+z*hp*crude
            eb=(R.e1*z+R.thz)*h_hi**2*P1**2*w2+z*hp*crude+3*(1+1/R.thz)*e*e*hp*H0
            # G2 = h1^2 (M+m0)^(1/2)
            kk=gk[:,None];gm=gg[:,None]*pw(q2,kk)
            G=h_hi**2;Gq=(gm*kk).sum(0)*iqh;Gqq=(gm*kk*(kk-1)).sum(0)*iqh**2
            dG=Gq*sw/6;lG=Gqq*w2/36+Gq*.5
            j1=1/m0**.5;j2=4/m0
            RG=(gg[:,None]*momG[:,None]).sum(0)
            dirG=(gg[:,None]*np.minimum(momG[:,None],(2*amax+m0)**.5*(near(kk)+pw(q2,kk))+R.cs*(2*amax+m0)**.5*3*pw(q2,kk)*(kk**2*w2/36*iqh**2+kk*.5*iqh+2*kk*iqh/6*sw*(j1+1)+j2+1.5))).sum(0)
            ec=(1+R.thc)*.25*h_hi**2*(R.cs*(w2*(lG+2*dG*j1+G*j2)+2*sw*(dG+G*j1)+1.5*G)+4.5*dirG*P1**2)
            ed=.375*(1+1/R.thc)*36*e*e*hp**2*H0**2
            Kp=(2*h_hi*(sw*(Bab+R.cs*(lP+Bab))+2*R.cs*gP)+2*hp*2*Rpsi+z*hp**2*sw+z*hp*crude)*1.0001;ef=Kp**2/(2*c.T6)
            om1=2*u1;E1=12*u1
            D=c.eta-om1-c.eta2*pw(q1,2*R.n1)-c.cE*E1*np.exp(-R.tau*w2)
            main=np.where(Blo>=0,2*h_lo*w1*Blo*(1-R.eP),2*h_hi*w2*Blo*(1+R.eP))-(1+R.thc)*.25*h_hi**4*w2
            val=main-ea-eb-ec-ed-ef-D/L
        if pts is not None: vals.append(val)
        i=int(np.argmin(val))
        if val[i]<worst: worst=float(val[i]);arg=(float(qc[i]),float(wc[i]),float(main[i]),float(D[i]/L),float(ea[i]),float(eb[i]),float(ec[i]),float(ed[i]),float(ef[i]),float((2*h_lo*w1*Blo)[i]))
        KJ=max(KJ,float(Kp.max()))
    c.KJ=KJ;c.dom=worst;c.domarg=arg;c.ncells=nc
    return (worst,KJ) if pts is None else np.concatenate(vals)
if __name__=='__main__':
    from design import best
    g=Grid(128);row=Row(Df=1200,K1=250);print('H0 %.3g'%row.H0)
    mu,rho=-2.5,.4;G=(etr(mu)-mu*rho-row.errE)/6
    d=best(g,rho,G,mu,ridge=1e-6,n1=row.n1,kap=row.kap,tau=row.tau,rel=.03)
    c=Cell(row,d.al,d.be,d.eta,d.L,(mu,mu),(rho,rho))
    import time;t=time.time();print(dominate(c),c.ncells,'cells',time.time()-t,'s');print('q,w,main,D/L,ea,eb,ec,ed,2hwB',[float('%.4g'%x) for x in c.domarg])
    c.integrals(g);print('net',c.margin(c.KJ),'fit',d.s_fit,'viol',d.viol,'eP',row.eP)
