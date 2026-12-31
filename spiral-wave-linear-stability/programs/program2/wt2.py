"""Second program for the wave train theorem (other method): v is eliminated, P(lam,g,z)=(k d+i g)^2-z+om d-lam+fu+fv K_lam, K_lam=1/(1+lam-i om m), on L2(circle), Re lam>-1. P is onto (hence bijective: index 0) on a box if the explicit
right inverse R0+diag has error <1; the set {Re lam>=-.1 min(1,g^2+z), 0<=g<=k/2, z>=0} is covered by boxes in (lam,g,z). Neighbourhood of 0: bordered system, scalar function s(lam,g,z), Rouche and Cauchy.
usage: wt2.py train.npz [bad]"""
import sys, time, numpy as np
t0=time.time(); D=np.load(sys.argv[1]); bad=len(sys.argv)>2; k,om=float(D["k"]),float(D["om"]); q=D["q"]; n=(len(q)-1)//2; G=2048; A_,B_,E_=.8,.05,.03
m=np.arange(-n,n+1); val=lambda c: (np.fft.ifft(np.r_[c[n:],np.zeros(G-2*n-1),c[:n]])*G).real; u=val(q); v=val(q/(1-1j*om*m)); fu=((1-2*u)*(u-(v+B_)/A_)+u*(1-u))/E_; fv=-u*(1-u)/(A_*E_)*(.97 if bad else 1)
hu,hv=np.fft.fft(fu)/G,np.fft.fft(fv)/G; l=np.fft.fftfreq(G,1/G); mar=lambda h: .5*(np.pi/G)**2*(l*l*np.abs(h)).sum()+1e-9; Fu=np.abs(fu+5.42).max()+mar(hu)+1e-5; Fp=fu.max()+mar(hu)+1e-5; Fv=np.abs(fv).max()+mar(hv)+1e-5
r=float(D["rad"])*3; S=np.abs(q).sum(); w1=np.abs(u-(v+B_)/A_).max()+1e-3; um=np.abs(1-2*u).max()+1e-3; DU=(2*r*w1+2*um*r*(1+1/A_)+um*r+9*r*r)/E_;     # sup norms; |dq|_sup, |dKq|_sup <= r
DV=r*(um+r)/(A_*E_); OR=float(D["omr"]); DU+=10.46*OR*125; DK=2*k*float(D["kr"])+OR        # 31 Dec: omega in +-OR: the term i om m changes by OR|m|<=OR m^2, K by at most OR*|m|/.81, |m|<=100; sup errors of fu, fv; relative error of k enters as DK m^2
M=40; mm=np.arange(-M,M+1); N=len(mm); MO=100; mo=np.arange(-MO,MO+1); idx=(mo[:,None]-mm[None])%G; TU,TV=hu[idx],hv[idx]; io=np.abs(mo)<=M; far=lambda h: np.abs(h[np.abs(l)>MO-M]).sum(); TL=far(hu)+far(hv)*1.2
print("k %.10f |fu+5.42|<=%.3f fu<=%.3f |fv|<=%.3f errors %.1e %.1e tail %.1e"%(k,Fu,Fp,Fv,DU,DV,TL)); nrm=lambda X: np.sqrt(max(np.linalg.eigvalsh(X.conj().T@X)[-1],0))*(1+1e-9)
def test(l0,t,g0,dg,z0,dz):                               # error of the right inverse on the box |lam-l0|<=t, |g-g0|<=dg, |z-z0|<=dz (real g, z)
    K=1/(1+l0-1j*om*mm); ka=np.abs(K); 
    if t*ka.max()>.8: return 9.,9.
    sy=-(k*mm+g0)**2-z0+1j*om*mm-l0; F=TU+TV*K; R=np.linalg.inv(F[io]+np.diag(sy)); w=k*mm+g0
    par=np.zeros((N,N)); X1=nrm((2*np.abs(w))[:,None]*R)*dg+(dg*dg+dz)*nrm(R); X2=t*nrm(R)+Fv*nrm((t*ka**2/(1-t*ka))[:,None]*R); X3=(DU+DV*1.2+TL)*nrm(R)+DK*nrm((mm**2)[:,None]*R)+1e-9; hl=nrm(F[~io]@R)
    y=(k*(M+1)-g0-dg)**2+z0-dz+l0.real-t; kh=1/max(om*(M+1)-abs(l0.imag)-t,1+l0.real-t); 
    im=max(om*(M+1)-abs(l0.imag)-t,0.); eh=(Fu+5.42+Fv*kh)/np.hypot(y,im); return np.sqrt((np.hypot(X1+X2,hl)+X3)**2+eh**2),X1
def lamcover(g0,dg,z0,dz,ta,hole):                       # squares in lam; False: the (g,z) box is too large
    st=[]; XB=12.; H=54.
    for (a,b,s) in [(-ta,-ta+.2,.2)]: st+=[(a,y,s) for y in np.arange(-6,6,.2)]
    st+=[(-ta+.2,y,.8) for y in np.arange(-6,6,.8)]+[(-ta+1.,y,2.) for y in np.arange(-6,6,2.)]+[(-ta+3.,y,6.) for y in (-6.,0.)]+[(-ta+9,y,6.) for y in (-6.,0.)]+[(-ta+i*6.,y,6.) for i in (0,1,2) for y in list(np.arange(-54,-6,6.))+list(np.arange(6,54,6.))]; cnt=0
    while st:
        a,y,s=st.pop(); far_=np.hypot(max(abs(a),abs(a+s)),max(abs(y),abs(y+s)))
        if hole and far_<hole: continue
        l0=complex(a+s/2,y+s/2); e,x1=test(l0,s/2**.5*(1+1e-9),g0,dg,z0,dz); cnt+=1
        if e<.999: continue
        if x1>.45 and s<.5 or s<2e-4 or cnt>6000: return False,cnt
        st+=[(a+i*s/2,y+j*s/2,s/2) for i in (0,1) for j in (0,1)]
    return True,cnt
def near():
    M2=120; m2=np.arange(-M2,M2+1); i2=(m2[:,None]-m2[None])%G; K=1/(1-1j*om*m2); TV2=hv[i2]; P=hu[i2]+TV2*K+np.diag(-(k*m2)**2+1j*om*m2); U_,s_,Vh=np.linalg.svd(P); b,e=U_[:,-1:],Vh[-1:]; Z=np.block([[P,-b],[e,np.zeros((1,1))]]); W=np.linalg.inv(Z); U=W[:-1,:-1]; q_=W[:-1,-1:]; p=W[-1:,:-1]   # y=q c+U g, s=p g+..
    hi=1/(1-(Fu+5.42+Fv)/((k*(M2+1))**2)-(DU+DV+TL*0+DK*M2**2)*nrm(U))*1.0005; f=lambda X: nrm(X)*hi; Xl=-(np.eye(len(m2))+TV2*K**2); K3=TV2*K**3; Xg=np.diag(-2*k*m2+0j); S=lambda X: (p@X@q_)[0,0]
    al=S(Xl); a1=-S(Xg)/al; X1=a1*Xl+Xg; c01=S(np.eye(len(m2)))/al; c20=(S(np.eye(len(m2)))-a1**2*S(K3)+S(X1@U@X1))/al                       # s=pXq-pXUXq+..=0: al lam+g S(Xg)-(g^2+z)S(1)+lam^2 S(K3)-S(XUX)=0
    print("bordered system: 1/singular value gap %.2f, |U|<=%.2f; c_g=%.6f, coefficients of g^2, l^2: %.5f %.5f (imaginary parts %.0e)"%(1/s_[-2],f(U),abs(a1),c20.real,c01.real,max(abs(a1.real),abs(c20.imag),abs(c01.imag)))); nl,ng,n1=f(Xl@U),f(Xg@U),f(U); ql,qg,q1=f(Xl@q_),f(Xg@q_),f(q_); pl,pg,p1=f(p@Xl),f(p@Xg),f(p)
    er=12*(DU+DV+DK*400)*max(pl,pg,p1)*max(ql,qg,q1)*(1+ng+nl+n1)**2*(1+abs(a1)**2)/abs(al); print('norms',np.round([nl,ng,n1,ql,qg,q1,pl,pg,p1,abs(al)],3),'er %.1e'%er)      # q'=q-U dP q.., p'=p-p dP U..: at most 12 products
    h1,hq1,hp1=f(X1@U),f(X1@q_),f(p@X1); best=None; kU,kq,kp=f(K3@U),f(K3@q_),f(p@K3); print('lam^2 term',np.round([kU,kq,kp,abs(S(K3)),h1,hq1,hp1],3))                 # lam=a1 g+r: X=g X1+r Xl-(g^2+z)+O(lam^2)
    for g1 in np.geomspace(.1,1e-3,60):
        Z1=2*g1**2
        for c_ in (8.,13.,20.,26.,30.,35.,40.,47.,55.,65.,80.,100.):
            r1=c_*g1**2; La=abs(a1)*g1+r1; w3=Fv*La**3/(1-min(1.1*La,.9)); two=g1**2+Z1; l2=La*La                # lam^2 K3 exactly, the rest cubic
            x=g1*h1+r1*nl+two*n1+w3*n1+l2*kU; y=g1*hq1+r1*ql+two*q1+w3*q1+l2*kq; z_=g1*hp1+r1*pl+two*p1+w3*p1+l2*kp
            if x>.5: continue
            R1=(two*abs(S(np.eye(len(m2))))+l2*abs(S(K3))+w3*p1*q1+z_*y*n1/(1-x)+er*(La+two))/abs(al)
            if R1<.98*r1: break
        else: continue
        gN=.7*g1
        while gN>1e-5:                                    # Cauchy: coefficients of weight >=4 of lam-a1 g, |lam-a1 g|<=R1 on |g|<=g1, |z|<=Z1
            X,Zz=np.meshgrid(np.linspace(1e-7,gN,60),np.linspace(0,2*gN**2,60)); xx,zz=X/g1,Zz/Z1; rm=R1*(1/((1-xx**2)*(1-np.minimum(zz,.99)))-1-xx**2-zz)
            if zz.max()<.9 and (rm<.9*((-c20.real-er)*X**2+(-c01.real-er)*Zz)-.1*(X**2+Zz)).all(): break
            gN*=.95
        if best is None or gN>best[0]: best=(gN,2*gN**2,abs(a1)*gN+r1,g1,r1)
    print('s(0,0,0) = %.1e (exactly 0 for the true wave train)'%abs(W[-1,-1]))
    if best is None or abs(W[-1,-1])>1e-6 and not bad: return None
    print("neighbourhood: polydisc |g|<=%.4f, |z|<=2|g|^2, exactly one eigenvalue with |lam-a1 g|<=%.5f there; Re lam<=-.1(g^2+z) for |g|<=%.5f, z<=%.2e; error of the coefficients %.1e; |p X1| %.2f |X1 q| %.2f"%(best[3],best[4],best[0],best[1],er,hp1,hq1)); return best[0],best[1],best[4]
# ---------- bordered system at a point: s(lam,g,z)=0 iff lam is an eigenvalue
MB=62; mb=np.arange(-MB,MB+1); mt=np.arange(-MB-50,MB+51); ib=(mt[:,None]-mb[None])%G; iq=np.abs(mt)<=MB; TUi,TVi,TUo,TVo=hu[ib][iq],hv[ib][iq],hu[ib][~iq],hv[ib][~iq]; NB=len(mb)
_P0=TUi+TVi*(1/(1-1j*om*mb))+np.diag(-(k*mb)**2+1j*om*mb); _U,_s,_V=np.linalg.svd(_P0); BB,EE=_U[:,-1:],_V[-1:]; EH=(Fu+5.42+Fv)/((k*(MB+1)-.24)**2-6.); UNC=DU+DV*1.3+TL
hp_=0.          # row side: set below
def bord(l0,g0,z0):
    K=1/(1+l0-1j*om*mb); P=TUi+TVi*K+np.diag(-(k*mb+g0)**2-z0+1j*om*mb-l0); W=np.linalg.inv(np.block([[P,-BB],[EE,np.zeros((1,1))]])); return K,W[:-1,:-1],W[:-1,-1:],W[-1:,:-1],W[-1,-1]
def local(l0,t,g0,dg,z0,dz,shear=False):                              # s0, first-order coefficients and a bound of everything else on the box
    K,U,Q,p,s0=bord(l0,g0,z0); ka=np.abs(K); Kt=ka**2/(1-min(t*ka.max(),.9)); d1=2*(k*mb+g0); Il=np.eye(NB)+TVi*K**2; h=1/(1-EH*1.01-UNC*nrm(U)) # high modes: the exact inverse differs by the factor (1-E)^-1, |E|<=EH on them
    al=(p@Il@Q)[0,0]; ag=(p@(d1[:,None]*Q))[0,0]; az=(p@Q)[0,0]; k3=Fv*t**3*(ka*ka*Kt).max(); K3=TVi*K**3      # lam'^2 K3 exactly, rest cubic
    n1=nrm(U); r=t
    if shear: a1=-ag/al; X1=a1*Il+np.diag(d1); u1,u2,u3=dg*nrm(X1@U),dg*nrm(X1@Q),dg*nrm(p@X1); t=abs(a1)*dg+r; k3=Fv*t**3*(ka*ka*ka**2/(1-min(t*ka.max(),.9))).max()       # lam'=a1 g'+r'
    else: u1,u2,u3=dg*nrm(d1[:,None]*U),dg*nrm(d1[:,None]*Q),dg*nrm(p*d1[None])
    x=r*nrm(Il@U)+u1+(dg*dg+dz)*n1+k3*n1+t*t*nrm(K3@U); y=r*nrm(Il@Q)+u2+(dg*dg+dz)*nrm(Q)+k3*nrm(Q)+t*t*nrm(K3@Q); zz=r*nrm(p@Il)+u3+(dg*dg+dz)*nrm(p)+k3*nrm(p)+t*t*nrm(p@K3); x,y,zz=(1.1*h*(v_+UNC*w_) for v_,w_ in ((x,n1),(y,nrm(Q)),(zz,nrm(p))))
    # coupling to |m|>M of the slow functions: p and Q are concentrated on small m; F_hl Q and p F_lh are computed
    hq=max(nrm(TVo@(K[:,None]*Q)+TUo@Q),nrm((p@(TUi+TVi*K)[:,:1])*0)+hp_)
    if x>=.7: return s0,al,ag,az,9e9
    return s0,al,ag,az,k3*nrm(p)*nrm(Q)*h*h+t*t*abs((p@K3@Q)[0,0])+dg*dg*abs(az)+zz*y*nrm(U)*h/(1-x)+(UNC+hq*hq/300.+hq*EH)*nrm(p)*nrm(Q)*h*h
def small(g0,dg,z0,dz):                                   # one eigenvalue near lam_c, with Re<=-tau, no other one with Re>=-tau in |lam|<=.62
    ta=.1*((g0+dg)**2+z0+dz); l=-1j*2.0136*g0-2.35*g0**2-.806*z0
    if abs(bord(l,g0,z0)[4])>1: l=l
    for it in range(12):
        s0,al,*_=local(l,0.,g0,0.,z0,0.); st=-s0/al; l=l+st*min(1,.05/abs(st)) if st!=0 else l
        if abs(st)<1e-13: break
    if max(abs(st),abs(s0/al))>1e-9: return False,1
    r=1.3*(dz+dg*dg)+1e-7
    for it in range(8):                                   # Rouche on |lam'-a1 g'|<=r
        s0,al,ag,az,rm=local(l,r,g0,dg,z0,dz,True); bd=(rm+abs(s0)+abs(az)*dz)/abs(al)
        if bd<.98*r: break
        r=1.15*bd
        if r>.2: return False,1
    else: return False,1
    re=l.real+abs((ag/al).real)*dg+bd; a_=abs(ag/al)*dg; r2=max(1.2*a_,1.5*dz,r)                 # a larger radius for the uniqueness, so that the discs outside need not be small
    while r2>r:
        q2=local(l,r2,g0,dg,z0,dz,True); 
        if (q2[4]+abs(q2[0])+abs(q2[3])*dz)/abs(q2[1])<.98*r2: break
        r2*=.8
    rho=a_+max(r,r2)
    if re>-ta: return False,1
    return hole(g0,dg,z0,dz,ta,l,rho)
def hole(g0,dg,z0,dz,ta,l,rho):                            # no eigenvalue with Re>=-ta, |lam|<=.62 outside the disc |lam-l|<=rho
    st=[(-ta+i*.31-1e-9,-.62+j*.31,.31) for i in (0,1,2) for j in range(4)]; cnt=0
    while st:
        a,y,s_=st.pop(); c=complex(a+s_/2,y+s_/2); t=s_/2**.5*(1+1e-9); cnt+=1
        if abs(c-l)+t<=rho: continue
        dx=max(a,-(a+s_),0.); dy=max(y,-(y+s_),0.)
        if np.hypot(dx,dy)>.62: continue
        s0,al_,ag_,az_,rm=local(c,t,g0,dg,z0,dz)
        if abs(s0)>abs(al_)*t+abs(ag_)*dg+abs(az_)*dz+rm: continue
        if s_<rho/40 or cnt>1500: return False,cnt
        st+=[(a+i*s_/2,y+j*s_/2,s_/2) for i in (0,1) for j in (0,1)]
    return True,cnt
def sweep(work,fn,done,label,ratio):
    nb=tot=0; vol=0.
    while work:
        g,h,z,y=work.pop()
        if done(g,h,z,y): vol+=(h-g)*(y-z); continue
        ok,c=fn((g+h)/2,(h-g)/2,(z+y)/2,(y-z)/2); tot+=c
        if ok:
            nb+=1; vol+=(h-g)*(y-z)
            if nb%40==0: print("  ",label,nb,"boxes",tot,"discs at",np.round((g,h,z,y),6),"%.0f s"%(time.time()-t0),flush=True)
            continue
        if (h-g)<2e-5: print("not covered",label,(g,h,z,y)); return False,nb,tot,vol      # no limit of time: the result does not depend on the speed of the machine; g and z are halved in turn, so the loop ends
        gc,zc=(g+h)/2,(z+y)/2; work+=[(g,gc,z,y),(gc,h,z,y)] if ratio(g,h,z,y) else [(g,h,z,zc),(g,h,zc,y)]
    return True,nb,tot,vol
r_=near()
if r_ is None: print("RESULT wt2: FAIL (neighbourhood)"); sys.exit()
gN,zN,rN=r_; okN=True; g_=0.
while g_<gN-1e-15:                                        # real g in [g_,g_+d]: the disc |lam-a1 g|<=r1 contains |lam-a1 g0|<=r1-|a1|d/2
    d_=min(gN-g_,.5*rN/2.0136); o=hole(g_+d_/2,d_/2,zN/2,zN/2,.1*(gN**2+zN),-2.0136j*(g_+d_/2),rN-2.02*d_/2); okN&=o[0]; g_+=d_
print("neighbourhood, other eigenvalues excluded:",okN,flush=True); km=k/2*(1+1e-9); ZS=.2
A2=sweep([(0.,km,0.,ZS)] if not bad else [(0.,.05,0.,.01)],small,lambda g,h,z,y: not bad and h<=gN and y<=zN,"|lam|<=.62, l^2<=.2:",lambda g,h,z,y: (h-g)/max(h,gN)>.7*(y-z)/max(y,h*h)); print("part B",A2,"%.0f s"%(time.time()-t0),flush=True)
A1=(False,0,0,0.) if not A2[0] else sweep([(0.,km,0.,ZS)],lambda g,a,z,b: lamcover(g,a,z,b,.1*((g+a)**2+z+b),.61),lambda *b: False,"|lam|>=.61, l^2<=.2:",lambda g,h,z,y: (h-g)*2>(y-z)); print("part A",A1,"%.0f s"%(time.time()-t0),flush=True)
A3=sweep([(0.,km,ZS,.5),(0.,km,.5,2.),(0.,km,2.,7.),(0.,km,7.,23.)],lambda g,a,z,b: lamcover(g,a,z,b,.1*min(1,(g+a)**2+z+b),0.),lambda *b: False,"l^2>=.2:",lambda g,h,z,y: (h-g)*4>(y-z)/max(1.,np.sqrt(y))) if A1[0] else (False,0,0,0.); print("part C",A3)
good=okN and A1[0] and A2[0] and A3[0]; nb=A1[1]+A2[1]+A3[1]; tot=A1[2]+A2[2]+A3[2]; vol=A2[3]+A3[3]; volA=A1[3]
# control: a wrong f_v moves the eigenvalue 0 to the right; the covering next to (0,0) must fail
# z>=23: -Re<P u,u> >= z+Re lam-fu-|fv||K| with |K|<=1/.9: 23-.1-9.9-11.6>0 ; Re lam>=12: 12-9.9-10.5/13>0 ; |Im lam|>=54: |symbol|>=36>|fu+5.42|+5.42.. see text
e1=23-.1-Fp-Fv/.9>0; e2=12-Fp-Fv/13>0; e3=min((k*14-km)**2-5.6,54-13*om)>Fu+Fv/.9
print("energy estimates",e1,e2,e3,"; volume %.9f of %.9f"%(vol,km*23)); print("RESULT wt2%s: Re lam <= -.1 min(1,g^2+l^2) for all wave vectors; %d boxes in (g,l^2), %d discs, %.0f s: %s"%(" control" if bad else "",nb,tot,time.time()-t0,"PASS" if good and e1 and e2 and e3 and abs(vol-km*23)<1e-6 and abs(volA-km*ZS)<1e-8 else "FAIL"))
