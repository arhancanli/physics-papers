# Set one: every number of Theorem 2.1 (d=3, all L >= 1000), of Table 1 (finite rings) and of the case d=2, in ball arithmetic (python-flint).
# usage: python3 constants_one.py            prints the numbers and RESULT PASS, or stops with an error
import math, os, sys
import numpy as np
from flint import arb, ctx
ctx.prec=120
here=os.path.dirname(os.path.abspath(__file__)); pi=arb.pi(); EUL=arb.const_euler()
A=lambda s: arb(str(s))
def up(x): return float(x.upper())
def lo(x): return float(x.lower())
bad=[]
def need(c,what):
    if not c: bad.append(what); print('CONDITION FAILS',what)
b=A('0.0918')
# --- lattice integrals
W3=(arb(6).sqrt()/(32*pi**3))*(arb(1)/24).gamma()*(arb(5)/24).gamma()*(arb(7)/24).gamma()*(arb(11)/24).gamma()/6
def Iplus(d,n):
    # upper sum of ch_+ eps^{-1/2} (decreasing in every |p_i|): value at the corner nearest to 0; cells at the origin: eps >= (4/pi^2)|p|^2
    c=np.cos(np.pi*np.arange(n)/n); tot=0.0
    if d==2:
        for i in range(0,n,100):
            s=c[i:i+100,None]+c[None,:]; e=4-2*s; v=np.where((s>0)&(e>0),s/2/np.sqrt(np.where(e>0,e,1)),0.0)
            if i==0: v[0,0]=0
            tot+=float(v.sum())
        cell=(math.pi/2)*(math.pi/2)*math.sqrt(2)*(math.pi/n)/math.pi**2          # int_cell pi/(2|p|) over the quarter disc of radius sqrt2 h
    else:
        for i in range(n):
            s=c[i]+c[:,None]+c[None,:]; e=6-2*s; v=np.where((s>0)&(e>0),s/3/np.sqrt(np.where(e>0,e,1)),0.0)
            if i==0: v[0,0]=0
            tot+=float(v.sum())
        cell=(math.pi/2)*(math.pi/2)*(3*(math.pi/n)**2/2)/math.pi**3              # octant of the ball of radius sqrt3 h: (pi/2) r^2/2
    return (tot/n**d+cell)*(1+1e-9)                                               # rounding: relative error of every term below 1e-11
# --- the constant m of Lemma 4.1 for all L >= L0, 0.399 L <= l <= L/2 (Lemma 4.2)
def psi(u): return 4*(1-(1-u).sqrt())**2/u**2
def m_all(L0,sig):
    L=arb(L0); l=A('0.399')*L; B=l*L**2; t=pi/L; lam_hi=4*t**2; lam_lo=lam_hi*(1-t**2/3); lg=L.log()+EUL
    axis=lg/(pi*L); two=(A('1.01')*lg/(2*pi)+arb(1)/12)/(2*l); line=1/(12*L); coth=arb(1)/(100*L)
    WL=W3+axis+two+line+coth
    Rm=40; S=arb(0); cnt={}
    for n in range(Rm+1):
        for i in range(-Rm,Rm+1):
            k=n*n+i*i
            if k<=Rm*Rm: cnt[k]=cnt.get(k,0)+1
    shell={}
    for k,v in cnt.items():
        for j in range(-Rm,Rm+1):
            r=k+j*j
            if 0<r<=Rm*Rm: shell[r]=shell.get(r,0)+v
    for r,v in shell.items():
        x=A('0.99')*r; u=1/x
        S+=v*((psi(u) if u<1 else arb(4))-1)/x
    S+=A('0.75')*2*pi/(Rm-2)                                                     # tail
    extra=(S+4)/(lam_lo*B)+2*lam_hi
    Sig=WL-2*b+2*b/B+6*b*b+extra
    q2=1/(1+lam_hi*b); q=q2.sqrt()
    return (1-sig)*q2*(2-12*b)-(1+q)/(4*q*b)*Sig-2*(1-q2)/B-4*q2*b*(1-q)/(l*(1+q)), S, WL-W3
def m_exact(L,l,sig=0.0):
    # Lemma 4.1 for one slab, sum over all modes; double precision, allowance 1e-6 (terms are positive, relative error of each below 1e-11)
    bb=0.0918; e1=4*np.sin(np.pi*np.arange(l)/(2*l))**2; k=np.arange(L//2+1); w=np.where((k==0)|(k==L//2),1.0,2.0); e2=4*np.sin(np.pi*k/L)**2
    E=(e2[:,None]+e2[None,:]).ravel(); Wt=(w[:,None]*w[None,:]).ravel(); lam=4*math.sin(math.pi/L)**2; B=l*L*L; tot=0.0
    for a in e1:
        e=a+E; h=1-bb*e; kap=np.maximum(e,lam); u=np.minimum(lam*h/kap,1.0)
        s=(1+np.sqrt(1-u)); tot+=float(np.sum(Wt*h*h/kap*4/(s*s)))                 # psi(u)=4/(1+sqrt(1-u))^2
    q2=1/(1+(1-sig)*lam*bb); q=math.sqrt(q2)
    return (1-sig)*q2*(2-12*bb)-(1+q)/(4*q*bb)*tot/B-2*(1-q2)/B-4*q2*bb*(1-q)/(l*(1+q))-1e-6
# --- the chain of Sections 6-8; returns log r / 1 where r bounds |[H,M_K]psi|
def chain(d,L,lmin,lmax,m,c1,lnN,p,name):
    a1,b1,rho,a2,b2,k1,k2,r0=[A(v) for v in p]; L=arb(L); lmin=arb(lmin); lmax=arb(lmax); m=arb(m); c1=A(c1); lnN=arb(lnN); La=L**(d-1); B=lmin*La
    G=(pi/L).sin()**2*lmin*L                                                      # G_B / L^(d-2)
    s1=m-a1-(c1+37*d*k1**2*L/lmin)/G; need(s1>0,name+' s1'); need(4*k1*La/B<A('0.01'),name+' kappa1'); need(2*k1*a1*La>1,name+' a1')
    M=1+1/(lmin-1)**2
    s2=1-((8*lmax/(3*L))*c1*M+arb(64)/3*d*k2**2*A('1.001')*M+(arb(64)*d/3*M).sqrt()/La)/a2**2; need(s2>0,name+' s2'); need(k2*2*La/B<A('0.02'),name+' kappa2')
    eta=b1-rho**2-2/B; dl=2*rho-4*r0; t2=dl*(pi/32).cos()-b2; need(eta>0 and t2>0 and a1>b1 and b2>a2 and r0<rho/16,name+' order')
    lB=(lmax*La+1).log(); V=lnN+(d-1)*L.log()
    p1=a1/s1*(-2*k1*(a1-b1)*La).exp()+(lB-eta**2*B/8).exp()
    p2=32*(2/s2*(-2*k2*(b2-a2)*La).exp()+2*(2*lB-t2**2*B/4).exp())
    dele=(4*lB-r0**2*B/8+r0).exp()
    r=d*V.exp()*(2*dele+(2*(4*p1+3*p2)).sqrt())
    return r.log()
# --- Section 9: the winding of the twisted state. Returns eta (probability of w != k)
def twist(d,L,lmin,lmax,m,levels,nu,lnN,q0,c,name):
    L=arb(L); La=L**(d-1); lmin=arb(lmin); lmax=arb(lmax); B=lmin*La; G=(pi/L).sin()**2*lmin*L; m=arb(m); c=arb(c)
    a1,b1,k1,rs=[A(v) for v in q0]; s1=m-a1-37*d*k1**2*L/lmin/G; need(s1>0 and a1>b1 and 2*k1*a1*La>1 and 4*k1*La/B<A('0.01'),name+' twist s1')
    eta=b1-rs**2-2/B; need(eta>0,name+' twist eta')
    p1=a1/s1*(-2*k1*(a1-b1)*La).exp()+((lmax*La+1).log()-eta**2*B/8).exp()
    M=(1+1/(lmin-1)**2)/c**4; tot=nu*p1; loss=arb(0); ok=True; rho2=rs**2; lB=(lmax*La+1).log(); cs=(pi/8).cos()
    kk=arb(1)/(16*(arb(d)/3).sqrt())                                              # kappa = kk L^(d-1) alpha; 2 d (64/3) kk^2 = 1/2
    for i in range(levels+1):
        J=levels-i; a=arb(120+8*J); s=1-(A('0.5')*A('1.001')*M+(2*arb(d)*64/3*M).sqrt()/a); need(s>0,name+' twist s')
        spec=2/s*(-2*kk*a).exp(); coh=2*(arb(2)**(i+1)*lB-A('0.04')*a*lmin*arb(2)**i*c**2).exp()
        tot+=7*arb(2)**J*8*(spec+coh); di=A('1.2')*2*a.sqrt()/(L**(d-1)).sqrt()/cs
        rh=rho2.sqrt(); need(3*di<2*(rh-di),name+' level %d'%i)
        if i==levels: need(3*di<rh,name+' last level')
        rho2=rho2-di**2/4; need(rho2>0,name+' rho')
    return tot, rho2
if __name__=='__main__':
    print('W_3 = %.10f'%up(W3)); I2=Iplus(2,12000); I3=Iplus(3,400); s2,s3=.5-2*I2,.5-math.sqrt(6)*I3
    print('I_2+ <= %.6f  s_0(d=2) >= %.6f   I_3+ <= %.6f  s_0(d=3) >= %.6f'%(I2,s2,I3,s3))
    print('limit of m for d=3: %.6f'%lo(3-15*b-W3/(2*b)))
    m0,S,dW=m_all(1000,arb(0)); m1,_,_=m_all(1000,A('0.01')); print('all L>=1000: m >= %.5f, with phases (1 per cent) >= %.5f; lattice sum <= %.3f, W_L-W <= %.5f'%(lo(m0),lo(m1),up(S),up(dW)))
    need(m0>A('0.215') and m1>A('0.205'),'m for L>=1000')
    rows=[l.split() for l in open(os.path.join(here,'parameters.txt')) if l.strip() and l[0]!='#']
    for r in rows:
        if r[0]=='THEOREM':
            lr=chain(3,1000,399,500,A('0.215'),A('0.2828'),50,r[1:9],'theorem'); print('THEOREM L=1000 ln N=50: ln r <= %.2f, ln r / L^2 <= %.4e'%(up(lr),up(lr)/1e6)); need(lr<-A('100.1'),'rate of the theorem')
            # every term of ln r is (polynomial in L, N <= exp(L^2/20000)) times exp(-c L^2) with c above 1.5e-4, so ln r / L^2 decreases in L (Section 8)
            a1,b1,rho,a2,b2,k1,k2,r0=[A(v) for v in r[1:9]]; print('  exponents: slab %.3e L^2, pair %.3e L^2'%(lo(2*k1*(a1-b1)),lo(2*k2*(b2-a2)))); need(k1*(a1-b1)>A('0.0002') and k2*(b2-a2)>A('0.0002'),'exponents')
        if r[0]=='TWIST':
            lev=int(math.floor((50-math.log(4*400))/math.log(2)))+1; tot,rh=twist(3,1000,399,500,A('0.205'),lev,arb(50).exp()/399,50,r[1:5],A('0.9999'),'twist theorem')
            print('TWIST L=1000, N=exp(50), %d levels: P(w != k) <= %.3e, smallest modulus^2 >= %.4f'%(lev,up(tot),lo(rh))); need(tot<A('0.0004'),'twist probability')
        if r[0]=='ROW':
            L,N=int(r[1]),int(r[2]); nu=min(q*2**j for q in (4,5,6,7) for j in range(60) if q*2**j*L>=2*N); lv=max(j for q in (4,5,6,7) for j in range(60) if q*2**j==nu)
            l0,l1=N//nu,-(-N//nu); m=min(m_exact(L,l0),m_exact(L,l1)); c1=float(9*math.pi*L/N)*(1+1e-12); lr=chain(3,L,l0,l1,m,c1,math.log(N),r[3:11],'row %d %d'%(L,N))
            sig=math.pi*l1/N/math.sqrt(3); c=1-(math.pi*l1/N)**2/6; mt=min(m_exact(L,l0,sig),m_exact(L,l1,sig))
            tot,rh=twist(3,L,l0,l1,mt,lv,nu,math.log(N),r[11:15],c,'row twist %d %d'%(L,N)); need(tot<A('0.01'),'row twist probability')
            print('ROW L=%d N=%d N/L=%d nu=%d l=%d,%d m=%.4f window=%.3f log10r=%.3f log10life=%.3f twist=%.2e'%(L,N,N//L,nu,l0,l1,m,c1*L,up(lr)/math.log(10),-up(lr)/math.log(10)+math.log10(.0025),up(tot)),flush=True)
        if r[0]=='PLANE':
            C=int(r[1]); L=float(r[2]); lr=chain(2,L,.399*L,.5*L,2*s2-1e-5,9*math.pi/C*(1+1e-12),math.log(C*L),r[3:11],'plane'); print('PLANE d=2 N/L=%d L=%.1e: log10 r = %.2f (with the limit value m = 2 s_0)'%(C,L,up(lr)/math.log(10)))
    # thresholds for L -> infinity: max over rho of min(0.4 pi^2 (m-rho^2), 3 rho^2)
    for nm,m in (('d=3 one-site',lo(3-15*b-W3/(2*b))),('d=3 collective',2*s3),('d=2 collective',2*s2)):
        c1=3*.4*math.pi**2*m/(3+.4*math.pi**2); print('LIMIT %s: m=%.5f window below %.5f L^(d-2), N/L >= %d k^2'%(nm,m,c1,math.ceil(9*math.pi/c1)))
    print('RESULT PASS' if not bad else 'RESULT FAIL %s'%bad); sys.exit(1 if bad else 0)
