# Floating-point check of single formulas (no part of the proofs): the packet equation (7.3) in three dimensions, the path (7.1), the commutator (4.4),
# and the splitting (3.8), (3.9) with the cancellation in Lemma 5.1, for random matrices. --control uses the wrong sign of m'(t) in (7.3) and must fail.
import sys, numpy as np
sg=-1 if '--control' in sys.argv else 1; bad=0
def ok(name,err,tol):
    global bad
    print(('ok   ' if err<tol else 'FAIL ')+name,'error %.1e'%err); bad+=not err<tol
c1=np.array([-1,9,-45,0,45,-9,1])/60; c2=np.array([2,-27,270,-490,270,-27,2])/180
F,w,t3=.3,.7,-.4; e=np.array([0,0,1.]); q0=np.array([.3,-.2,2.]); k0=np.array([.5,.1,-.6])
tt=lambda t:np.linspace(t3,t,4001)
def path(t):   # closed formula (7.1), any initial point
    s,s3=w*t,w*t3; return q0+k0*(t-t3)+e*F/w**2*(-(s-s3)*np.sin(s3)+np.cos(s3)-np.cos(s)), k0+e*F/w*(np.sin(s)-np.sin(s3))
def X(t,z): return np.exp(.3*t)*(z[0]**3+z[0]*z[1]**2-2j*z[2]**2*z[1]+z[2])
def lapX(t,z): return np.exp(.3*t)*(6*z[0]+2*z[0]-4j*z[1])
def G(t,x):
    q,k=path(t); m=1+sg*1j*F*(t-t3); T=tt(t); K=np.array([path(a)[1] for a in T]); Q=np.array([path(a)[0] for a in T])
    L=(K**2).sum(1)/2+F*np.cos(w*T)*Q[:,2]; S=((L[1:]+L[:-1])/2).sum()*(T[1]-T[0]); d=x-q
    return m,d/m, m**-1.5*np.exp(1j*k@d+1j*S-F*(d@d)/(2*m))
psi=lambda t,x:(lambda m,z,g:g*X(t,z))(*G(t,x))
t,x,d=.8,np.array([.7,.4,2.3]),.02
ht=sum(c*psi(t+(j-3)*d,x) for j,c in enumerate(c1))/d
la=sum(c*psi(t,x+(j-3)*d*np.eye(3)[i]) for i in range(3) for j,c in enumerate(c2))/d**2
m,z,g=G(t,x); lhs=(1j*ht+la/2+F*np.cos(w*t)*x[2]*psi(t,x))/g; rhs=1j*.3*X(t,z)+lapX(t,z)/(2*m*m); ok('(7.3) packet equation, 3D',abs(lhs-rhs),1e-5)
q,k=path(t); ok('(7.1) path: second derivative',np.abs(sum(c*path(t+(j-3)*d)[0] for j,c in enumerate(c2))/d**2-F*np.cos(w*t)*e).max(),1e-7)
# (4.4): expectation of i[p^2/2-B, A_f] in a function h(x)=exp(-a|x-b|^2+i c x): numerical derivative of the flow is replaced by direct integration on a grid
n=56; L=7.; g1=(np.arange(n)+.5)*2*L/n-L; Xg=np.meshgrid(g1,g1,g1,indexing='ij'); h3=(2*L/n)**3; r=np.sqrt(sum(a*a for a in Xg)); kk=np.meshgrid(*[2*np.pi*np.fft.fftfreq(n,2*L/n)]*3,indexing='ij',sparse=True)
R0=2.; f=R0*np.tanh(r/R0); f1=1/np.cosh(r/R0)**2; fr=f/r; b=np.array([.8,-.5,.6]); H=np.exp(-.9*sum((a-c)**2 for a,c in zip(Xg,b))+1j*(.7*Xg[0]-.4*Xg[2])); D=lambda u,i:np.fft.ifftn(1j*kk[i]*np.fft.fftn(u))
fx=[fr*a for a in Xg]; div=f1+2*fr; Af=-1j*(sum(fx[i]*D(H,i) for i in range(3))+.5*div*H); HH=-.5*sum(D(D(H,i),i) for i in range(3))-H/r
left=2*np.real(1j*(np.vdot(HH,Af)))*h3
gr=[D(H,i) for i in range(3)]; rad=sum(Xg[i]*gr[i] for i in range(3))/r; kin=(f1*abs(rad)**2+fr*(sum(abs(a)**2 for a in gr)-abs(rad)**2)).sum()*h3
lapdiv=sum(D(D(div.astype(complex)*np.exp(-(r/7)**24),i),i) for i in range(3)); right=kin-.25*np.real((lapdiv*abs(H)**2).sum())*h3-(f/r**2*abs(H)**2).sum()*h3
ok('(4.4) commutator with the truncated dilation',abs(left-right)/abs(right),2e-2)
# (3.8),(3.9), Lemma 3.2(a), Lemma 5.1: random matrices, D_Z(t) = random holomorphic vector, H_Z = H_X + i tau B
rng=np.random.default_rng(4); N=7; c=lambda *s:rng.normal(size=s)+1j*rng.normal(size=s); M=c(N,N); H0=M+M.conj().T; M=c(N,N); B=M@M.conj().T/N; V=[c(N) for _ in range(3)]
Z=1-.13j; HZ=lambda Z:H0-Z*B
def ph(t,Z): return V[0]+.1*Z*V[1]*np.exp(1j*.6*t)+.05*Z**2*V[2]*np.cos(t)
def Dv(t,Z): return ph(t,Z)/np.sqrt(np.vdot(ph(t,np.conj(Z)),ph(t,Z)))
der=lambda fn,t,h=.02:sum(c*fn(t+(j-3)*h) for j,c in enumerate(c1))/h
lam=.4; Gz=lambda t,Z:1j*der(lambda a:Dv(a,Z),t)-HZ(Z)@Dv(t,Z)+lam*Z*Dv(t,Z)
t=.9; Zb=np.conj(Z); D1,Db=Dv(t,Z),Dv(t,Zb); l1=lam*Z; ell=np.conj(lam*Zb)-np.vdot(Gz(t,Zb),D1); ok('Lemma 3.2(a): two formulas for ell',abs(ell-(l1-np.vdot(Db,Gz(t,Z)))),1e-7)
ps=c(N); dps=-1j*HZ(Z)@ps; a=np.vdot(Db,ps); v=ps-a*D1; da=np.vdot(der(lambda s:Dv(s,Zb),t),ps)+np.vdot(Db,dps); dv=dps-da*D1-a*der(lambda s:Dv(s,Z),t)
ok('(3.9) equation for a',abs(da-(-1j*ell*a+1j*np.vdot(Gz(t,Zb),v))),1e-7); ok('(3.9) equation for v',np.abs(dv-(-1j*HZ(Z)@v+1j*a*(Gz(t,Z)+(ell-l1)*D1)-1j*np.vdot(Gz(t,Zb),v)*D1)).max(),1e-7)
tau=.13; lhs=2*np.real(np.conj(a)*da)+2*np.real(np.vdot(v,dv)); rhs=2*ell.imag*abs(a)**2+2*tau*np.vdot(v,B@v).real+2*np.imag(np.conj(a)*np.vdot(Gz(t,Z)-Gz(t,Zb),v))-2*np.imag(a*(ell-l1)*np.vdot(v,D1))+2*np.imag(np.vdot(Gz(t,Zb),v)*np.vdot(v,D1))
ok('Lemma 5.1: exchange terms',abs(lhs-rhs),1e-6)
print('RESULT check_formulas','FAILED' if bad else 'PASSED'); sys.exit(int(bad>0))
