"""SECOND PROGRAM for the energy estimate, n>=96 (other proof than energy.py: no covering in lam). usage: energyb.py SOL SER A|B [bad]
The second variable v=K_lam y is kept. For y with values in all angular modes and v_j=y_j/(1+lam0-i om j), any complex kappa_j:
 -Re<P y,(1+iB)y> >= (1-th)|D y|^2+Phi,  Phi=sum D_j|y_j|^2-Re<(1-iB)f_u y,y>-Re<(1-iB)f_v v,y>+Re sum conj(kappa_j v_j)[(1+lam0-i om j)v_j-y_j]   (the last sum is zero),
 D_j=mu_j-p0^2(1+b_j^2/th)+Re lam0-(om j-Im lam0)b_j, kappa_j=g(2-i om j)/|2-i om j|, b_j=-sign(j)min(1,|j|/12). For FREE (y,v) the form Phi is affine in (Re lam0, Im lam0) and increases with Re lam0: so Phi>=c|y|^2 at lam0=-.1+-i om/2 gives it for the whole
 half strip Re lam0>=-.1, |Im lam0|<=om/2. r: pieces with the variation of f_u, f_v (Legendre expansion in r at every angle), potentials directly from the solution file (r<60), from the series (r>=60).
Sets: A: 96<=n<=139, r<=n/4.9-.5, p0=2.6; B: n>=140, r<=n/4.8275+10.5, p0=1.8. mu_j(r): least value of (n+j)^2/r^2 over the allowed n."""
import sys, os, time, numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import core2; core2.GAUGE=1.; from core2 import Background, AA, BB, EPS
from numpy.polynomial import legendre as Lg
bg=Background(sys.argv[1]); S=np.load(sys.argv[2]); SET=sys.argv[3]; fac=1.7 if len(sys.argv)>4 else 1.; om=bg.om; J,LP=96,56; j=np.arange(-J,J+1); n_=len(j); th,g=.8,8.; p0,c=(2.6,4.) if SET=="A" else (1.8,2.); b=-np.sign(j)*np.minimum(1,np.abs(j)/12); t0=time.time()
a=2-1j*om*j; ka=g*a/np.abs(a); NT=768; ang=2*np.pi*np.arange(NT)/NT; ix=(j[:,None]-j[None]); far=np.abs(ix)>LP; W=(1-1j*b)[:,None]; q2=np.sqrt(2.)
lowest=lambda r: (max(96.,4.9*(r+.5)) if SET=="A" else max(140.,4.8275*(r-10.5)))
def mu(r0,r1): return np.clip(lowest(r0)+j,0,None)**2/r1**2
FU,FV=20.76,10.46; CP=(FU+FV/2+g/2)*q2; edge=np.abs(j)>J-LP        # norm of all couplings between |j|<=J and |j|>J (|1-iB|<=sqrt2)
mo=om*(J+1)-om/2-p0**2*(1+1/th)-.1; mv=g*(np.abs(2-1j*om*(J+1))-1.1-om/2-.1); outer=mo-2*CP>c and mv-2*CP>0
def test(fu,fv,m,du,dv):                                   # Phi-c|y|^2>0 for all potentials within du, dv (sup norms) of the given ones
    s=1e-9
    for li in (om/2,-om/2):
        D=m-p0**2*(1+b*b/th)-.1-om*j*b+li*b-c-q2*(du+dv/2)-CP*edge; M=np.real(np.conj(ka)*(1-.1+1j*li-1j*om*j))-q2*dv/2-CP*edge*1.
        A=W*fu; F=np.zeros((2*n_,2*n_),complex); F[:n_,:n_]=np.diag(D)-.5*(A+A.conj().T); X=-.5*W*fv-.5*np.diag(ka); F[:n_,n_:]=X; F[n_:,:n_]=X.conj().T; F[n_:,n_:]=np.diag(M)
        if D.min()<-60 or M.min()<=0: return False
        try: np.linalg.cholesky(F+0*s-np.eye(2*n_)*s*np.abs(np.diag(F)).max())
        except np.linalg.LinAlgError: return False
    return True
def toep(f): co=np.fft.fft(f)/NT; return np.where(far,0,co[ix%NT]),np.abs(co[np.abs(np.fft.fftfreq(NT,1/NT))>LP]).sum()
cnt=0
def piece(cu,cv,A,E,xa,xb):                                # Legendre coefficients (order x angle) on the cell A+E(1+x)
    global cnt; st=[(xa,xb)]
    while st:
        u,w=st.pop(); xc,h=(u+w)/2,(w-u)/2; k=np.arange(len(cu)); P=Lg.legvander(np.array([xc]),len(cu)-1)[0]; var=np.minimum(h*k*(k+1)/2,2.); var[0]=0; du,dv=[float((np.abs(z)*var[:,None]).sum(0).max())*1.002+2*float(np.abs(z[-2:]).sum(0).max()) for z in (cu,cv)]; fu,ru=toep(P@cu); fv,rv=toep(P@cv); cnt+=1
        if du+dv<12 and test(fac*fu,fac*fv,mu(A+E*(1+u),A+E*(1+w)),fac*(du+ru)+2e-5,fac*(dv+rv)+2e-5): continue
        if h<2e-3: print("RESULT energyb %s: FAIL at r=%.3f"%(SET,A+E*(1+xc))); sys.exit(1)
        st+=[(u,xc),(xc,w)]
xg,wg=Lg.leggauss(16); PM=(Lg.legvander(xg,15)*wg[:,None]).T*((2*np.arange(16)+1)/2)[:,None]; rmax=139/4.9-.5 if SET=="A" else 60.; nod=[z for z in bg.nod if z>=2-1e-9]; cells=0
for A,Z in zip(nod,nod[1:]):
    if A>=rmax: break
    parts=2 if Z-A>.75 else 1
    for q in range(parts):
        a0=A+(Z-A)*q/parts; E=(Z-A)/parts/2; U=[]; V=[]
        for x in xg:
            r=a0+E*(1+x); u,ps=bg.coef(r); f=np.zeros((2,NT),complex); f[0][bg.m%NT]=u*np.exp(1j*bg.m*(ps-bg.phi(r))); f[1][bg.m%NT]=f[0][bg.m%NT]/(1-1j*om*bg.m); uu,vv=(np.fft.ifft(f,axis=1)*NT).real; w=uu-(vv+BB)/AA; U.append(((1-2*uu)*w+uu*(1-uu))/EPS); V.append(-uu*(1-uu)/(AA*EPS))
        piece(PM@np.array(U),PM@np.array(V),a0,E,-1.,1.); cells+=1
txt=""
if SET=="B":                                               # r>=60: wave train+rest; n/r>=4.8275(1-10.5/r), (n+j)/r>=4.8275-(50.7-j)/r grows with r for j<=50, and is >=4.8275(1-10.5/60) for the others
    Q=S["Q"][:,0]; N=int(S["N"]); al=np.arange(-N,N+1); Kq=1/(1-1j*om*al); tf=lambda z:(np.fft.ifft(np.bincount(al%NT,weights=z.real,minlength=NT)+1j*np.bincount(al%NT,weights=z.imag,minlength=NT))*NT).real; u,v=tf(Q[0]),tf(Q[0]*Kq); e=lambda z: sum(np.abs(z[i]).sum()*60.**-i for i in range(1,len(Q))); eu,ev=e(Q),e(Q*Kq); w=u-(v+BB)/AA
    fu,fv=((1-2*u)*w+u*(1-u))/EPS,-u*(1-u)/(AA*EPS); du=(1.02*(np.abs(-2*w+2-4*u).max()*eu+np.abs((1-2*u)/AA).max()*ev)+4*eu*(eu+ev))/EPS; dv=(1.02*np.abs(1-2*u).max()*eu+eu*eu)/(AA*EPS); l=4.8275*(1-10.5/60); m=np.minimum(np.clip(l+j/60.,0,None)**2,l*l); Fu,ru=toep(fu); Fv,rv=toep(fv); far_ok=test(fac*Fu,fac*Fv,m,fac*(du+ru),fac*(dv+rv)); txt=" r>=60: rest %.3f %.3f %s;"%(du,dv,far_ok); outer&=far_ok
r2=min(np.clip(96+i,0,None)**2/4.-p0**2*(1+1/th)-.1+om*abs(i)*min(1,abs(i)/12)-om/2 for i in range(-500,1))-(FU+FV/.9)*q2; outer&=r2>c           # r<2: the crude bound is enough
y=q2/c; Dy=np.sqrt(2/(4*c*(1-th))); gap,tau=(3.5,1.8) if SET=="A" else (2.,1.); com=np.exp(-gap*tau)*(2*(Dy+.8*y)+(6/1.5**2+1/14.)*y)
print("RESULT energyb %s: c=%.1f, |y|<=%.3f|g|, |D y|<=%.3f|g|, commutator %.4f; %d half cells, %d pieces;%s r<2 margin %.1f; %.0f s: %s"%(SET,c,y,Dy,com,cells,cnt,txt,r2,time.time()-t0,"PASS" if outer and com<.8 else "FAIL"))
