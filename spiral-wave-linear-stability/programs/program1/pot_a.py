"""PROGRAM 1 for (F2), DPOT and the allowance of the tail (31 Dec 2026): bounds on WHOLE cells (Legendre coefficients in r, |P_n|<=1; Zernike functions on the disk, |r^|m| P_i^(0,|m|)(2r^2-1)|<=1), no sample radii. usage: pot_a.py SOL SER_FULL POTS
 u_om=u_0+(om-om_c)u_1 (r<=60) is the approximate solution of the existence proof, U*=u_om*+z, sup|z|<=1.45e-8 (whole plane), |om*-om_c|<=DO=3e-10. LIP: |f_u(U+d)-f_u(U)|+|f_v(U+d)-f_v(U)|/.9<=LIP*sup(d) for |u|,|v|<=1.02 on the way."""
import sys, numpy as np
from numpy.polynomial import legendre as Lg
z=np.load(sys.argv[1]); s=np.load(sys.argv[2]); pot=np.load(sys.argv[3]); om=float(z["omega"]); assert om==1.3660379085573==float(s["omega"])==float(pot["om"]); DO=3e-10; Z0=1.45e-8; UP=1+1e-9; A,B,EPS=.8,.05,.03; LIP=(2*1.33+2*1.02)/EPS+2*1.02/(A*EPS)*(1+1/.9)
m=z["m"]; sn=z["nodes"]; nb=z["b"].shape[1]; km=1/(1-1j*om*m); g=1024; Bp=[Lg.legint(np.r_[np.zeros(n),np.sqrt((2*n+1)/2)],2,lbnd=-1) for n in range(2,2+nb)]      # bubbles: second antiderivatives of the normalized Legendre polynomials
def shapes(x,h): return np.array([(2-3*x+x**3)/4,h*(1-x-x*x+x**3)/4,(2+3*x-x**3)/4,h*(-1-x+x*x+x**3)/4]+[Lg.legval(x,b) for b in Bp]).T
def dat(q,c): return np.concatenate([z["y"+q][c],z["y"+q][c+1],z["b"+q][c]])
def leg(F,x,w): n=len(x); return (Lg.legvander(x,n-1)*w[:,None]*(2*np.arange(n)+1)/2).T@F                                            # Legendre coefficients of a polynomial of degree <n
x14,w14=Lg.leggauss(14); x27,w27=Lg.leggauss(27); W1=np.zeros(len(sn)-1); far=W1*0; l1=W1*0
for c in range(len(sn)-1):
    h=(sn[c+1]-sn[c])/2; best=0.
    for q in range(8):                                     # eight parts of the cell: the sum of the suprema of the coefficients stays close to the supremum of the sum
        t=-1+(q+(x14+1)/2)/4; C=np.abs(leg(shapes(t,h)@dat("1",c),x14,w14)); best=max(best,C.sum()); l1[c]=max(l1[c],np.abs(leg(shapes(t,h)@dat("",c),x14,w14)).sum())
    W1[c]=best*UP; U=np.zeros((27,g),complex); V=U.copy(); u=shapes(x27,h)@dat("",c); U[:,m%g]=u; V[:,m%g]=u*km; U,V=[np.fft.ifft(a,axis=1)*g for a in (U,V)]; w=U-(V+B)/A; p,q=((1-2*U)*w+U*(1-U))/EPS,-U*(1-U)/(A*EPS); fr=np.abs(np.fft.fftfreq(g,1/g))>54; far[c]=sum(np.abs(leg((np.fft.fft(a,axis=1)/g)[:,fr],x27,w27)).sum()*k for a,k in ((p,1.),(q,1/.9)))*UP+1e-12
i=np.arange(z["d"].shape[1]); N=np.sqrt(2*(np.abs(m)[:,None]+2*i+1.)); W1d=(np.abs(z["d1"])*N).sum()*UP; Um=(np.abs(z["d"])*N).sum(1); Vm=Um*np.abs(km); e0=(m==0)*1.; wm=Um+(Vm+B*e0)/A; cv=np.convolve; lc=np.abs(np.arange(-2*m[-1],2*m[-1]+1))>54; fard=((cv(e0+2*Um,wm)+cv(Um,e0+Um))/EPS+cv(Um,e0+Um)/(A*EPS*.9))[lc].sum()*UP
in43=sn[:-1]<44-1e-9; W43=max(W1[in43].max(),W1d); W60=W1[sn[1:]>29].max(); Lu=max(l1.max(),Um.sum()); F=max(far[in43].max(),fard); er=pot["er"]; tab=(er[:,0]+er[:,1]/.9).max()
dK=DO*(W43+Lu/(2*om)*1.01); d43=Z0+max(DO*W43,dK); op=LIP*d43+DO*1.01*10.42*max(j/(.81+max(om*j-om/2,0)**2) for j in range(1,60))+DO*59      # the second line of the model: K_om changes too; then K_lam in P; last term: i(om*-om_c)j, |j|<=59 (core 32, counting 58)
print("derivative in om, sum of the suprema of the coefficients: disk %.1f, r<=44 %.1f, [29,60] %.1f; sup of the coefficients of u %.3f; (F2): %.3e; change of P by omega and z: %.3e; tables of program 1: %.2e; coefficients |l|>54: cells %.2e, disk %.2e"%(W1d,W1[in43].max(),W60,Lu,d43,op,tab,far[in43].max(),fard))
D1,D2=op+tab+1e-9,op+F+1e-9; print("DPOT: program 1 %.3e, program 2 (without quadrature) %.3e"%(D1,D2))
# the tail, frequency om* instead of om_c
Q,a=s["Q"],s["a"]; e=DO**np.arange(1,Q.shape[1]); P60=60.**-np.arange(19); dU=((np.abs(Q[:,1:]).sum(2)@e+s["r0"])*P60).sum(); dA=((np.abs(a[:,1:])@e+s["ra"])*P60).sum(); dA1=((np.abs(a[:,1:])@e+s["ra"])*P60*np.arange(19)/60).sum(); N_=int(s["N"]); Up=((np.abs(Q[:,0])*np.abs(np.arange(-N_,N_+1))).sum(1)*P60).sum()
# series against elements on [29,60] (own bound): D=u_m exp(i m b)-U_m, b=phase of the elements minus phase of the series; values at N1 radii a cell plus d^2/8 sup|D''|
ac=a[:,0]; Qc=Q[:,0]; qv=np.arange(19.); al=lambda r,k=0: sum(c*r**(-q-k)*(1 if k==0 else -q if k==1 else q*(q+1)) for q,c in enumerate(ac)); Ph=lambda r: ac[0]*r+ac[1]*np.log(r)-sum(ac[q]*r**(1.-q)/(q-1) for q in range(2,19)); ag=z["ag"]; hs=np.diff(sn); ph=np.r_[0,np.cumsum(hs*(ag[1:]+ag[:-1])/2)]; mQ=np.arange(-N_,N_+1); kp=np.abs(mQ)<=m[-1]; N1=1200; gl=0.
for c in range(len(sn)-1):
    if sn[c+1]<=29: continue
    L=hs[c]; x=np.linspace(-1,1,N1+1); r=sn[c]+L*(x+1)/2; r[-1]-=1e-13; slope=(ag[c+1]-ag[c])/L; mid=sn[c]+L/2; B2=abs(slope-al(mid,1))+L/2*sum(q*(q+1)*abs(v)*sn[c]**(-q-2.) for q,v in enumerate(ac)); B1=abs((ag[c]+ag[c+1])/2-al(mid))+L/2*B2; e_=r-sn[c]; b=(ph[c]+e_*ag[c]+e_*e_/2*slope-ph[-1])-(Ph(r)-Ph(60.)); C=leg(shapes(x14,L/2)@dat("",c),x14,w14); am=np.abs(m); d1=Lg.legder(C)*2/L; d2=Lg.legder(C,2)*4/L**2; s0,s1,s2=[np.abs(q).sum(0) for q in (C,d1,d2)]
    DD=(s2+2*am*B1*s1+(am*B2+am**2*B1**2)*s0).sum()+sum(q*(q+1)*np.abs(Qc[q]).sum()*sn[c]**(-q-2.) for q in range(19)); u=shapes(x,L/2)@dat("",c)*np.exp(1j*np.outer(b,m)); U=sum(Qc[q][None]*(r**-float(q))[:,None] for q in range(19)); gl=max(gl,(np.abs(u-U[:,kp]).sum(1)+np.abs(U[:,~kp]).sum(1)).max()+(L/N1)**2/8*DD)
print("series against elements on [29,60]: %.2e, potentials %.2e (used: 1.2e-4)"%(gl,LIP*gl)); assert LIP*gl<1.2e-4
D0,q2=3.2,.5; c=(20.76+10.42/.9+1.9+.1)*D0+1+q2; Zl=(.8*D0**.5+np.sqrt(.64*D0+c))**2; Ju=(Zl+om/2*D0)/om; Jd=np.sqrt(40*Ju*Zl); b1=dA*UP; b2=1.5*dA+dA1; T1=2*b1*Jd+(b2+b1/60+1.6*b1)*Ju+b1*b1*1600*D0+DO*Ju+DO*10.42*40/.81*D0      # A_t g: |Lap u|<=Zl, |J u|<=Ju, |J d_r u|<=Jd
T2=D0*max(1.2e-4+LIP*(Z0+DO*(W60+Lu)),LIP*(Z0+2*dU+2.2*b1*Up)); print("tail: change of the series at fixed angle %.2e, of a(r) %.2e; |Lap A_t|<=%.0f, |J A_t|<=%.0f, |J d_r A_t|<=%.0f; turning %.2e, potentials %.3e; allowance %.3e"%(dU,b1,Zl,Ju,Jd,T1,T2,T1+T2))
en=2**.5*LIP*(Z0+gl+max(DO*(W60+Lu),2*dU+2.2*b1*Up)); print("energy part (energy.py uses the series for r>=44): potentials of the true spiral change Q by at most %.2e"%en); ok=d43<4e-8 and D1<2e-5 and D2<1.7e-5 and T1+T2<4.5e-4 and en<1e-4; print("RESULT pot_a: (F2) %.2e<4e-8, DPOT %.3e<2e-5, %.3e<1.7e-5, tail %.3e<4.5e-4: %s"%(d43,D1,D2,T1+T2,"PASS" if ok else "FAIL"))
