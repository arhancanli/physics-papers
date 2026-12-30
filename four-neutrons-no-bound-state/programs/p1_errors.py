# Program 1, three-body part: error terms for q in [q1,q2] (upper bounds by boxes): e1 interpolation at the Gauss nodes, e2 radii beyond rmax, e3 linear interpolation in E.
# all in the norm  sum_{cc'} int int u_c(a) u_c'(b) |R_cc'(a,b)|_HS^2 a^2 da b^2 db ; |K_cc'|^2 <= F_c(k12) F_c'(k13)/|T|^2
import numpy as np, sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from p1_weight import *
CL={0:1.,1:1.,2:1.5,3:2.5}
def Fmaj(c,re2,ab2): # complex vectors: Re k^2 >= re2, |k|^2 <= ab2
    e=np.exp(-np.multiply.outer(c['al'],re2)); s=0
    for n,l in enumerate(c['ls']): s=s+np.sqrt((2*c['J']+1)/(4*pi)*CL[l])*ab2**(l/2)*np.tensordot(abs(c['c'][n]),e,1)
    return s*s
class Real: # sup of F_c(k) over |k-k0|<=d for real k, from a table with a Lipschitz margin
    def __init__(s,sy,kmax=60.,h=.005):
        s.h=h; k=np.arange(0,kmax,h); s.tab=[]; s.win=[.02,.05,.1,.15,.2,.3,.4,.6,.8,1.2,1.6,3.2,6.4]
        for c in sy.ch:
            v=0.; 
            for n,l in enumerate(c['ls']):
                ee=np.exp(-np.outer(k*k,c['al'])); g=k**l*(ee@c['c'][n]); K1=k+h; ab=np.abs(c['c'][n]); al=c['al']  # |g|<=max at the two grid points + h^2/8 sup|g''|, g'' bounded term by term on [k,k+h]
                g2=(l*(l-1)*K1**max(l-2,0))*(ee@ab)+2*(2*l+1)*K1**l*(ee@(ab*al))+4*K1**(l+2)*(ee@(ab*al*al)); gm=np.maximum(np.abs(g),np.append(np.abs(g[1:]),0.))+h*h/8*g2+1e-15; v=v+(2*c['J']+1)/(4*pi)*gm*gm
            t=[]
            for w in s.win:
                m=int(np.ceil(w/h))+1; x=np.concatenate([np.full(m,0.),v,np.full(3*m,0.)]); step=1 # 3m zeros: no wrap of the shifts to k=0; for k>kmax the last entry (floor 1e-30) is an upper bound
                out=x.copy(); span=0
                while span<2*m: a=min(step,2*m-span); out=np.maximum(out,np.roll(out,-a)); span+=a; step=span if span>0 else 1
                t.append(out[:len(v)])
            s.tab.append(np.array(t))
        s.n=len(k)
    def sup(s,c,k0,d): j=np.minimum(np.searchsorted(s.win,d),len(s.win)-1); i=np.minimum((k0/s.h).astype(int),s.n-1); return s.tab[c][j,i]
def interp_error(sy,ed,ub,q,n,rhos=(1.6,2.2,3,4,5.5,8),nth=16,nb=3,ng=24):
    E=2*q*q/3; nc=len(ed)-1; wI=(ed[1:]**3-ed[:-1]**3)/3; tot=0.; worst=[]; N=sy.nc; ge=np.linspace(0,np.pi,ng+1); gc=(ge[1:]+ge[:-1])/2; dg=np.pi/ng/2; wx=np.abs(np.cos(ge[1:])-np.cos(ge[:-1]))
    for i in range(nc):
        m,h=(ed[i]+ed[i+1])/2,(ed[i+1]-ed[i])/2; th=(np.arange(nth)+.5)*np.pi/nth
        for k in range(nc):
            be=np.linspace(ed[k],ed[k+1],nb+1); bc=(be[1:]+be[:-1])/2; db=(be[1]-be[0])/2; best=np.full((N,N),np.inf)
            for rho in rhos:
                A,Bx=h/2*(rho+1/rho),h/2*(rho-1/rho); X=(m+A*np.cos(th))[:,None,None]; Y=(Bx*np.sin(th))[:,None,None]; dX=(A*np.pi/nth/2*(np.abs(np.sin(th))+np.pi/nth/2))[:,None,None]; dY=(Bx*np.pi/nth/2*(np.abs(np.cos(th))+np.pi/nth/2))[:,None,None]
                b=bc[None,:,None]; c_,s_=np.cos(gc)[None,None,:],np.sin(gc)[None,None,:]; dbv=db+(b+db)*dg; Ym=Y+dY
                v12=np.hypot(b*c_+X/2,b*s_); d12=dbv+dX/2; v13=np.hypot(X+b*c_/2,b*s_/2); d13=dX+dbv/2; lo12=np.maximum(v12-d12,0)**2; lo13=np.maximum(v13-d13,0)**2
                T=lo12+.75*np.maximum(np.abs(X)-dX,0)**2-Ym**2+E
                if T.min()<=0: continue
                f1=[Fmaj(c,lo12-Ym**2/4,(v12+d12)**2+Ym**2/4) for c in sy.ch]; f2=[Fmaj(c,lo13-Ym**2,(v13+d13)**2+Ym**2) for c in sy.ch]; fac=4*rho**(-(n-1.))/(rho-1)
                for c in range(N):
                    for d in range(N): B2=(8*pi**2*(f1[c]*f2[d]/T**2*wx).sum(2)).max(); best[c,d]=min(best[c,d],fac**2*B2)
            v=(best*ub[i][:,None]*ub[k][None,:]).sum()*wI[i]*wI[k]; tot+=v; worst.append((v,i,k))
    worst.sort(reverse=True); return 2*sqrt(tot),worst[:3]
def out_error(sy,rl,ed,ub,q,ubo,amax=72.,ng=200): # a>rmax, all b; radii above 72: norm below 1e-9, t_tail.py
    E=2*q*q/3; rm=ed[-1]; a=[rm]; 
    while a[-1]<amax: a.append(a[-1]+(.25 if a[-1]<40 else 1.))
    al_=np.array(a); bl=[]; uu=[]
    for i in range(len(ed)-1):
        m=max(1,int(np.ceil((ed[i+1]-ed[i])/.25))); z=np.linspace(ed[i],ed[i+1],m+1); bl+=list(z[:-1]); uu+=[ub[i]]*m
    nin=len(bl); bl=np.array(bl+list(al_)); uu=np.array(uu+[ubo]*(len(al_)-1)); wa=(al_[1:]**3-al_[:-1]**3)/3; wb=(bl[1:]**3-bl[:-1]**3)/3
    ac=((al_[1:]+al_[:-1])/2)[:,None,None]; da=((al_[1:]-al_[:-1])/2)[:,None,None]; bc=((bl[1:]+bl[:-1])/2)[None,:,None]; db=((bl[1:]-bl[:-1])/2)[None,:,None]; ge=np.linspace(0,np.pi,ng+1); g=((ge[1:]+ge[:-1])/2)[None,None,:]; dg=np.pi/ng/2; wx=np.abs(np.cos(ge[1:])-np.cos(ge[:-1])); tot=0.
    sym=np.where(np.arange(len(wb))<nin,2.,1.)
    for i in range(len(wa)):
        c_,s_=np.cos(g[0]),np.sin(g[0]); b=bc[0]; dbv=db[0]+(b+db[0])*dg; A=ac[i,0,0]; dA=da[i,0,0]; v12=np.hypot(b*c_+A/2,b*s_); d12=dbv+dA/2; v13=np.hypot(A+b*c_/2,b*s_/2); d13=dA+dbv/2; T=np.maximum(v12-d12,0)**2+.75*(A-dA)**2+E
        f1=[rl.sup(c,v12,d12) for c in range(sy.nc)]; f2=[rl.sup(c,v13,d13) for c in range(sy.nc)]
        for c in range(sy.nc):
            for d in range(sy.nc): tot+=wa[i]*ubo[c]*(sym*wb*uu[:,d]*8*pi**2*(f1[c]*f2[d]/T**2*wx).sum(1)).sum()
    return sqrt(tot)
def e_error(sy,rl,ed,ub,q1,q2,ng=32,ms=.2):
    E1,E2=2*q1*q1/3,2*q2*q2/3; bl=[];uu=[]
    for i in range(len(ed)-1):
        m=max(3,int(np.ceil((ed[i+1]-ed[i])/ms))); z=np.linspace(ed[i],ed[i+1],m+1); bl+=list(z[:-1]); uu+=[ub[i]]*m
    bl=np.array(bl+[ed[-1]]); uu=np.array(uu); wb=(bl[1:]**3-bl[:-1]**3)/3; bc=((bl[1:]+bl[:-1])/2)[:,None]; db=((bl[1:]-bl[:-1])/2)[:,None]; ge=np.linspace(0,np.pi,ng+1); g=((ge[1:]+ge[:-1])/2)[None,:]; dg=np.pi/ng/2; wx=np.abs(np.cos(ge[1:])-np.cos(ge[:-1])); tot=0.
    for i in range(len(wb)):
        A,dA=bc[i,0],db[i,0]; b=bc; dbv=db+(b+db)*dg; c_,s_=np.cos(g),np.sin(g); v12=np.hypot(b*c_+A/2,b*s_); d12=dbv+dA/2; v13=np.hypot(A+b*c_/2,b*s_/2); d13=dA+dbv/2; T=np.maximum(v12-d12,0)**2+.75*max(A-dA,0)**2; r=(1/np.sqrt(np.maximum(T+E1,1e-30))-1/np.sqrt(T+E2))**4
        f1=[rl.sup(c,v12,d12) for c in range(sy.nc)]; f2=[rl.sup(c,v13,d13) for c in range(sy.nc)]
        for c in range(sy.nc):
            for d in range(sy.nc): tot+=wb[i]*uu[i,c]*(wb*uu[:,d]*8*pi**2*(f1[c]*f2[d]*r*wx).sum(1)).sum()
    return sqrt(tot)
def gauss_angle_error(sy,ed,ub,q,ge,ng,j2,rhos=(1.5,2.,3.,4.5,7.),nth=10,ms=.5):
    """bound of the HS norm (weights u) of the error of the Gauss rule in the angle for a block j<=j2/2, and (second value) of the total HS^2 (Parseval) ; Gauss error <= (64/15) h B rho^(-2ng)/(1-rho^-2)"""
    E=2*q*q/3; bl=[];uu=[]
    for i in range(len(ed)-1): m=max(2,int(np.ceil((ed[i+1]-ed[i])/ms))); z=np.linspace(ed[i],ed[i+1],m+1); bl+=list(z[:-1]); uu+=[ub[i]]*m
    bl=np.array(bl+[ed[-1]]); uu=np.array(uu); wb=(bl[1:]**3-bl[:-1]**3)/3; lo,hi=bl[:-1],bl[1:]; n=len(lo); a1,a2=lo[:,None,None],hi[:,None,None]; b1,b2=lo[None,:,None],hi[None,:,None]; e1=np.zeros((n,n)); e2=0.
    for g1,g2 in zip(ge[:-1],ge[1:]):
        best=np.full((n,n),np.inf); best2=np.full((n,n),np.inf); h=(g2-g1)/2; m=(g1+g2)/2
        for rho in rhos:
            th=(np.arange(nth)+.5)*np.pi/nth; A,B=h/2*(rho+1/rho),h/2*(rho-1/rho); gr=m+A*np.cos(th); d=A*np.pi/nth/2; gi=np.minimum(B*np.sin(th)+B*np.pi/nth/2,B); ch=np.cosh(gi); c1=np.clip(np.cos(gr)-d,-1,1); lower=np.where(c1<0,c1*ch,c1)[None,None,:] # Re cos >= lower
            f=lambda x,y:x*x+y*y+2*x*y*np.minimum(lower,0)
            def mn(x1,x2,y1,y2): # min of x^2+y^2+2xy lower over the box (lower may be < -1)
                L=np.minimum(lower,0); return np.minimum.reduce([f(x1,np.clip(-x1*L,y1,y2)),f(x2,np.clip(-x2*L,y1,y2)),f(np.clip(-y1*L,x1,x2),y1),f(np.clip(-y2*L,x1,x2),y2)])
            r12=mn(b1,b2,a1/2,a2/2); r13=mn(a1,a2,b1/2,b2/2); chs=np.cosh(2*gi)[None,None,:]; p12=b2**2*chs+a2**2/4+a2*b2*ch[None,None,:]; p13=a2**2+b2**2/4*chs+a2*b2*ch[None,None,:]; T=r12+.75*a1**2+E
            if T.min()<=0: continue
            S1=sum(np.sqrt(Fmaj(c,r12,p12))[...,None]*0+0 for c in []) if False else None; tot=np.zeros((n,n,nth))
            F1=[Fmaj(c,r12,p12) for c in sy.ch]; F2=[Fmaj(c,r13,p13) for c in sy.ch]
            for c in range(sy.nc):
                for dd_ in range(sy.nc): tot+=(uu[:,c]*wb)[:,None,None]*(uu[:,dd_]*wb)[None,:,None]*F1[c]*F2[dd_]/T**2
            fac=64/15*h*rho**(-2.*ng)/(1-rho**-2)*ch.max(); gro=np.exp((j2/2+2.5)*gi)[None,None,:]*2*pi
            best=np.minimum(best,(fac*np.sqrt(tot)*gro).max(2)); best2=np.minimum(best2,(fac*8*pi**2*tot*np.exp(5*gi)[None,None,:]).max(2))
        e1+=best; e2+=best2.sum()
    return sqrt((e1**2).sum()),e2
def hs_region(sy,rl,E,al_,ua,bl,ub_,ng=160):
    """sum_{cc'} int_{a in al_} int_{b in bl} u u' 8 pi^2 int F F'/T^2 by boxes; ua,ub_ [box,c]"""
    wa=(al_[1:]**3-al_[:-1]**3)/3; wb=(bl[1:]**3-bl[:-1]**3)/3; ge=np.linspace(0,np.pi,ng+1); g=((ge[1:]+ge[:-1])/2)[None,:]; dg=np.pi/ng/2; wx=np.abs(np.cos(ge[1:])-np.cos(ge[:-1])); b=((bl[1:]+bl[:-1])/2)[:,None]; db=((bl[1:]-bl[:-1])/2)[:,None]; c_,s_=np.cos(g),np.sin(g); tot=0.
    for i in range(len(wa)):
        A,dA=(al_[i+1]+al_[i])/2,(al_[i+1]-al_[i])/2; dbv=db+(b+db)*dg; v12=np.hypot(b*c_+A/2,b*s_); d12=dbv+dA/2; v13=np.hypot(A+b*c_/2,b*s_/2); d13=dA+dbv/2; T=np.maximum(np.maximum(v12-d12,0)**2+.75*(A-dA)**2,((A-dA)**2+np.maximum(b-db,0)**2)/2)+E
        KT=np.minimum(wa[i]*wb[:,None]/np.maximum(T,1e-300)**2,(2*dA*2*db))  # a^2b^2/T^2<=1 because T>=(a^2+b^2)/2
        f1=[rl.sup(c,v12,d12) for c in range(sy.nc)]; f2=[rl.sup(c,v13,d13) for c in range(sy.nc)]
        for c in range(sy.nc):
            for d in range(sy.nc): tot+=ua[i,c]*(ub_[:,d]*8*pi**2*(f1[c]*f2[d]*KT*wx).sum(1)).sum()
    return tot
def ucol(ev,rs,q1,q2,xf=1): X=xboxes(xf); return np.array([ev.inv(a,b,X[:-1],X[1:],q1,q2)[1].max(1) for a,b in zip(rs[:-1],rs[1:])])
def inner_error(sy,rl,ev,r0,q1,q2,rmax=20.): # a<r0 or b<r0
    a=r0*np.concatenate([[0],np.geomspace(.02,1,14)]); b=np.concatenate([a,r0*np.geomspace(1,rmax/r0,110)[1:]]); return sqrt(2*hs_region(sy,rl,2*q1*q1/3,a,ucol(ev,a,q1,q2),b,ucol(ev,b,q1,q2)))
def large_q(sy,rl,ev,q0,amax=72.,h=.2):
    """HS norm of the whole operator, valid for ALL q>=q0 and all directions. s=2q/3. P^2>=(s-a)^2, and (s-a)^2/(k^2+.75a^2+1.5s^2) increases with s>=a and decreases with a<=s (derivatives (s-a)(2k^2+1.5a^2+3as)>=0 and <=0): S(a,c;q)>=D0+(s0-a2)^2/2 H(.75a2^2+1.5 s0^2) for a<=a2<=s0, S>=D0 beyond.
    p3^2/q^2>=(1/3-a/q)^2 for a<q/3: w>=1+cw(1-2/(1+(1/3-a2/q0)^2)) for a<=a2<=q0/3, w>=1-cw beyond.  T increases with q."""
    r=np.concatenate([np.arange(0,40,h),np.arange(40,amax+1,1.)]); s0=2*q0/3; U=[]
    for a2 in r[1:]:
        wl=1+ev.cw*(1-2/(1+max(0.,1/3-a2/q0)**2)); k2=.75*a2*a2+1.5*s0*s0; i=int(np.searchsorted(ev.t2,k2)); f=1.
        if i>=len(ev.t2): i=len(ev.t2)-1; f=ev.t2[-1]/k2
        p=max(0.,s0-a2)**2/2*f; u=np.zeros(ev.nc)
        for c in range(ev.nc):
            pr=[k for k in ev.H if c in k and k[0]!=k[1]]
            if not pr: u[c]=4/(wl*(ev.D0[c]+p*ev.H[c,c][i])); continue
            (i1,i2)=pr[0]; M=np.linalg.inv(np.diag([ev.D0[i1],ev.D0[i2]])+p*np.array([[ev.H[i1,i1][i],ev.H[i1,i2][i]],[ev.H[i1,i2][i],ev.H[i2,i2][i]]]))*4/wl; k=0 if c==i1 else 1; u[c]=M[k,k]+abs(M[0,1])*(ev.tau if k==0 else 1/ev.tau)
        U.append(u)
    U=np.array(U); return sqrt(hs_region(sy,rl,2*q0*q0/3,r,U,r,U))
def report(sy,rl,q1,q2,ed,ub,ubo,nf,ge,ng,JM,ev=None):
    """all analytic error terms"""
    e1=interp_error(sy,ed,ub,q1,nf)[0]; e2=out_error(sy,rl,ed,ub,q1,ubo); e3=e_error(sy,rl,ed,ub,q1,q2) if q2>q1 else 0.; e4,h2=gauss_angle_error(sy,ed,ub,q1,ge,ng,JM); r=dict(nodes=e1,outer=e2,E=e3,angle=e4,parseval=h2); r['inner']=inner_error(sy,rl,ev,ed[0],q1,q2) if ed[0]>0 else 0.; return r
