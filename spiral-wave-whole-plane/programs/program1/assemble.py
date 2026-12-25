# constants of the fixed point argument from the logs and data (upper bounds, each rounded up)
import numpy as np, sys, os, re, pickle
from flint import arb, acb, ctx
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ubar import *; from fe import *
ctx.prec=110; S=sys.argv[1]; k0=.08; sig=5.42; up=lambda x,f=1.001: x*f
core=open(S+'/core_cert.log').read(); tail=open(S+'/tail_cert.log').read(); assert 'RESULT core PASS' in core and 'RESULT tail True' in tail
g=re.search(r'R1 (\S+) R2 (\S+) M (\d+) nb (\d+) q_lo (\S+) .* q_hi (\S+) C0 (\S+) Cs (\S+) tau2 (\S+) CD (\S+)',core); R1,R2,M,nb,qlo,qhi,C0,Cs,tau2,CD=[float(x) for x in g.groups()]
g=re.search(r'r>=(\S+): .* total q_T (\S+) ; \|R\| (\S+) \|DR\| (\S+)',tail); Rc,qT,nR,nDR=[float(x) for x in g.groups()]; ell=R1-Rc
u={x:Ubar(S+'/ub%sx.npz'%x) for x in 'pmc'}; ub=u['c']; om=ub.om; Jr=ub.J; ub2=Ubar(S+'/ub%sx.npz'%'c'); ub2.extend(int((R2-1)/ub.h))
# 1. ranges of f_u, f_v and the discarded modes |m|>40 on a fine grid
R=Rad(ub.nb,ub.h,32); km=1/(1-1j*om*ub.m); lo,hi,fvm,cut,supu=9,-9,0,0,[9,-9]
for j in range(1,ub2.J+1):
    r=1+ub.h*(j-1)+ub.h/2*(R.x+1); z=ub2.poly(R,j)/np.sqrt(r)[:,None]; a=grid(z,1024); b=grid(z*km,1024); f1=fu(a,b,ub.p); f2=fv(a,b,ub.p); lo=min(lo,f1.min());hi=max(hi,f1.max());fvm=max(fvm,np.abs(f2).max()); cut=max(cut,2*np.abs(z[:,41:]).sum(1).max()); supu=[min(supu[0],a.min(),b.min()),max(supu[1],a.max(),b.max())]
D=Disk0(ub.D0,ub.MU,ub.h,60); z=ub.disk(D); a=grid(z,1024);b=grid(z*km,1024); f1=fu(a,b,ub.p); lo=min(lo,f1.min());hi=max(hi,f1.max());fvm=max(fvm,np.abs(fv(a,b,ub.p)).max()); cut=max(cut,2*np.abs(z[:,41:]).sum(1).max())
lo-=.25;hi+=.25;fvm+=.15; print('f_u in [%.2f,%.2f], |f_v|<=%.2f (with allowance .25/.15 for the grid and r>%g); u,v in [%.4f,%.4f]; discarded modes %.1e'%(lo,hi,fvm,R2,*supu,cut))
sup_s=max(hi+sig,-lo-sig); G41=1/np.hypot(sig,om*(M+1)); E0=2*k0/(2*np.sqrt(sig))+(2*.03+2*.03+k0**2+.03+.03)/sig; hiM=(sup_s*G41+fvm*G41/np.hypot(1,om*(M+1)))/(1-E0)
eta=(ub.h/2)**2/np.sqrt((nb+4)*(nb+3)*(nb+2)*(nb+1))*1.6*np.exp(k0*.5); etaD=(np.sqrt(2)+3/(2*np.sqrt(sig)))/(33*35); assert max(eta,etaD)<G41
wf=np.exp(k0*.25); d1=wf*(sup_s*G41+fvm*max(eta,etaD,G41/np.hypot(1,om*(M+1))))/(1-E0); en=(4.4/.03+42)*(cut+1e-6); qc=np.hypot(wf*qhi,d1)+en*C0*wf
print('sup|f_u+sigma| %.2f, 1/|sigma+i omega 41| %.5f, eta %.1e %.1e, |Gamma0 E0| %.3f ; delta_1 %.4f delta_M %.4f ; background change e_n C0 %.1e ; q_c %.4f'%(sup_s,G41,eta,etaD,E0,d1,hiM,en*C0,qc))
# 2. cut-off terms
rr=np.linspace(Rc,3000,300001); lW=logWp(np.minimum(rr,399))+.5*np.log(rr)+np.where(rr>399,11.5*np.log(np.maximum(rr,399)/399),0); wW=np.exp(-2*(lW-lW[0])); cum=np.r_[np.cumsum((wW[1:]+wW[:-1])[::-1]/2*np.diff(rr)[::-1])[::-1],0]; sel=rr<=R1; Lam=up(np.sqrt((cum/wW)[sel].max()+1e-3),1.01)
q0=ub.qh; q=ub.qh; m=np.arange(q.shape[1]); l2=lambda c: np.sqrt((np.where(m>0,2,1)*np.abs(c)**2).sum()); aj=ub.a; Phi=sum(l2(m*q[j])*Rc**-j for j in range(10)); DPhi=sum(abs(aj[i])*l2(m*m*q[j])*Rc**-(i+j) for i in range(8) for j in range(8))+sum(j*l2(m*q[j])*Rc**-(j+1) for j in range(1,8)); e=1.1155; ne=e/(1-k0**2)
nphi=(2*np.sqrt(6/(5*ell))*DPhi+(np.sqrt(12/ell**3)+np.sqrt(6/(5*ell))/Rc)*Phi)*Lam*ne; rest=2*1.5/ell*nDR+(6/ell**2+1.5/ell/Rc)*nR+2*1.5/ell*Phi*ne; q2=wf*qT+wf*qlo*nphi+qc*(1.02*rest+.012*nphi)+.004; ngc=nphi+rest
hiM*=wf; q=np.sqrt(qc**2+q2**2+hiM**2); beta=1/(1-q); print('Lambda %.3f |Phi| %.3f |D Phi| %.3f ; neutral part of g_c %.3f, rest %.3f ; q_T %.4f ; q_2 %.4f ; TOTAL q %.4f beta %.3f'%(Lam,Phi,DPhi,nphi,rest,qT,q2,q,beta))
# 3. nonlinear constants, everything per |h|
n1=np.hypot(1,ngc); Y=wf*(CD+.02)*n1; LL=(1+qc)*n1+Cs*n1*1.0; Gg=np.sqrt((hi+fvm+(k0/2)**2)*Y*Y+LL*Y); Wz2=Gg*Y/np.sqrt(2); 
W60=np.exp(logWp(Rc))[0]; Phi1=sum(2*(m*np.abs(q0[j])).sum()*Rc**-j for j in range(10)); lam_r=np.sqrt(cum/wW+1e-9); w2=np.exp(-2*lW); A1=1.05*Phi1*Phi*ne**2*np.sqrt(2*np.pi*(lam_r**4*w2*np.gradient(rr)).sum())
yz=nR*1.02; A2=1/W60*yz*(nDR+nR*(k0+1)+7.1)/np.sqrt(2); A3=.02*.12; zb2=3*(A1+A2+A3); print('tail squares: neutral %.3f, regular %.3f'%(A1,A2)); 
fuu=(2+6*max(1.01,supu[1])+.0)/.03; fuu=max(abs(2-6*supu[1]+2*(supu[0]+.05)/.8),abs(2-6*supu[0]+2*(supu[1]+.05)/.8))/.03; fuv=(1+2*max(0,-supu[0])+2*max(0,supu[1]-1))/(.8*.03)
K0=1.02*(fuu/2+fuv)*(2*Wz2+2*zb2); print('Y %.2f grad %.1f |W z^2| %.1f tail part %.2f |f_uu| %.1f |f_uv| %.1f ; K0 %.3e ; threshold rho < 1/(4 K0 beta^2) = %.3e'%(Y,Gg,Wz2,zb2,fuu,fuv,K0,1/(4*K0*beta**2)))
thr=1/(4*K0*beta**2); CsT=Cs*n1; res={x:pickle.load(open(S+'/res%s.pkl'%x,'rb')) for x in 'pmc'}; ok=True
for x in 'mcp':
    r=res[x]; rho=r['rho']; hn=beta*(rho+K0*(2*beta*rho)**2); print('node omega %.13f s %.6e rho_w %.3e (< threshold %s) |s-s_node| <= %.3e'%(r['om'],r['s'],rho,rho<thr,CsT*hn)); ok&=rho<thr
sg=[np.sign(res[x]['s'])*(abs(res[x]['s'])>CsT*beta*res[x]['rho']*1.01) for x in 'mp']; ok&=(sg[0]*sg[1]<0); print('sign change of s between the end nodes:',sg)
# 4. interval: interpolation of the nodes; series by Cauchy from the complex disc
ser=pickle.load(open((sys.argv[2] if len(sys.argv)>2 else S+'/serD.pkl'),'rb')); tb=ser['tau']; Rs=arb(ub.Rs); I=acb(0,1); hh=arb(ub.h)/2; a=[acb(arb(x,y),arb(0,y)) for x,y in ser['a']]; Jx=len(a)-1; N=ser['N']; W=np.exp(logWp(1+ub.h*(np.arange(Jr+1)-.5)))
ph=a[0]*Rs+a[1]*Rs.log()-sum((a[i]*Rs**(1-i)/(i-1) for i in range(2,Jx+1)),acb(0))+arb(ub.t0); ar=sum((a[i]*Rs**(-i) for i in range(Jx+1)),acb(0)); nB=lambda i,t:(float(np.sqrt((t[i]**2*R.wq).sum()))*1.0001)
nV,nS,nV2,nS2=nB(-2,R.B0),nB(-1,R.B0),nB(-2,R.B2),nB(-1,R.B2); mis=0.; T=[sum(ser['DR'][j][t]*float(ub.Rs)**-j for j in range(Jx+1)) for t in range(3)]; rad=lambda z: float(np.hypot(float(z.real.rad()),float(z.imag.rad())))
for mm in range(0,N+1):
    b=lambda j: acb(arb(complex(ser['qc'][j][N+mm]).real,ser['qr'][j][N+mm]),arb(complex(ser['qc'][j][N+mm]).imag,ser['qr'][j][N+mm])); qm=[b(j) for j in range(Jx+1)]; ex=(I*mm*ph).exp(); g0=sum((qm[j]*Rs**(-j) for j in range(Jx+1)),acb(0)); gr=sum((qm[j]*(-j)*Rs**(-j-1) for j in range(Jx+1)),acb(0)); uu=g0*ex; d=(gr+I*mm*ar*g0)*ex
    V=rad(Rs.sqrt()*uu/hh**arb(1.5)); X=rad((Rs.sqrt()*d+uu/2/Rs.sqrt())/hh**arb(.5)); c=mm*mm/(ub.Rs-ub.h)**2+om*mm+33; mis+=(1 if mm==0 else 2)*2*np.pi*(V*(nV2+c*nV)+X*(nS2+c*nS))**2
t=(res['p']['om']-res['m']['om'])/2; assert abs((res['p']['om']+res['m']['om'])/2-res['c']['om'])<1e-15; dt=tb-1.01*t
fac=.3850*t**3/dt**3*1.001; M1=(np.sqrt(mis)+(T[0]+T[1]+T[2])*200)*fac*W[Jr]*1.05   # cubic interpolation error with three nodes, Cauchy: third derivative <= 6 rho/(tb-t)^3
A,B,CC=u['m'],u['p'],u['c']; n_=dict(w=0.,wm=0.,d=0.,dm=0.,u=0.); sw=sd=0.; f=np.where(ub.m>0,4*np.pi,2*np.pi)
for j in range(1,Jr+1):
    r=1+ub.h*(j-1)+ub.h/2*(R.x+1); pa,pb,pc=A.poly(R,j),B.poly(R,j),CC.poly(R,j); w=(pb-pa)/2; d=pb+pa-2*pc
    for key,v in(('w',w),('wm',w*ub.m),('d',d),('dm',d*ub.m),('u',pc)): n_[key]+=W[j]**2*(R.wq[:,None]*np.abs(v)**2*f).sum()
    sw=max(sw,((2*np.abs(w).sum(1)+2*np.abs(d).sum(1))/np.sqrt(r)).max())
n_={k_:np.sqrt(v)*1.01+1e-10 for k_,v in n_.items()}; nu1=n_['w']+n_['d']; v1=nu1+.54*t*n_['u']; sv1=sw+.54*t*3; v2=n_['d']+2*t*.54*nu1+.8*t*t*n_['u']; v3=3*t*.54*n_['d']+3*.8*t*t*nu1+2.*t**3*n_['u']
R3=3*t*n_['dm']+3*fuu*sw*n_['d']+(6/.03+3*83.4)*sw*sw*(nu1+v1)+3*fuv*(sv1*n_['d']+sw*v2)+fvm*v3
rho=1.25*max(res[x]['rho'] for x in 'mcp')+M1+.0642*R3; ok&=rho<thr; print('interval, half width %.1e: series interpolation error %.2e, third order part %.2e -> rho_w <= %.3e < threshold %s'%(t,M1,.0642*R3,rho,rho<thr))
kp=[pickle.load(open(S+'/ser%s.pkl'%x,'rb'))['k'] for x in 'mp']; kk=[min(x[0]-x[1] for x in kp),max(x[0]+x[1] for x in kp)]; ex=ser['k'][1]*(t/dt)**2*1.5+1e-15
print('omega in [%.13f, %.13f]; k in [%.12f, %.12f]; wavelength in [%.10f, %.10f]'%(res['m']['om'],res['p']['om'],kk[0]-ex,kk[1]+ex,2*np.pi/(kk[1]+ex),2*np.pi/(kk[0]-ex)))
print('RESULT assembly','PASS' if ok and q<1 else 'FAIL')
