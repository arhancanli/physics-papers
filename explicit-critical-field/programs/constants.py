# Checks of the constants in the text of the paper that the three programs for the certificate take as given (floating point).
# Each true statement must hold and each control, marked "control", must fail. About a minute, below 300 MB.
import numpy as np,itertools
from math import pi,sqrt,exp
from scipy.special import ive
rng=np.random.default_rng(17);ok=[]
def rep(name,val,good,ctl=False): ok.append(bool(good)!=ctl);print(('control: ' if ctl else '')+name,'%.5g'%val,'holds' if good else 'fails')
# 1 number of monomials after repeated commutators with Y (weights 1 for S+-, 4 for sg)
def paths(start,n,wg=4):
    d={start:1}
    for _ in range(n):
        e={}
        for (i,j),c in d.items():
            if i: e[i,j+1]=e.get((i,j+1),0)+c*i
            if j: e[i+2,j-1]=e.get((i+2,j-1),0)+c*wg*j
        d=e
    return sum(d.values())
c2,c4,n4=paths((2,0),2),paths((2,0),4),paths((0,1),4)/2
rep('S+S- after two commutators',c2,c2==12);rep('S+S- after four commutators',c4,c4==624);rep('n after four commutators',n4,n4==144)
rep('sum for one site 3*2*2*624+2*6*144',12*c4+12*n4,12*c4+12*n4==9216);rep('weight 2 in the place of 4 gives 624',paths((2,0),4,2),paths((2,0),4,2)==624,True)
# direct: two copies of three sites
def low(i,n):
    d=2**n;st=np.arange(d);M=np.zeros((d,d));m=(st>>i)&1==1;M[st[m]^(1<<i),st[m]]=1;return M
S=[low(i,6) for i in range(6)];w2=w4=0
for t in range(20):
    y=(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))*rng.choice([0,1],size=(3,3));Y=sum(y[a,b]*S[a].T@S[3+b] for a in range(3) for b in range(3));Y=Y+Y.conj().T
    r=max(abs(y).sum(0).max(),abs(y).sum(1).max());ad=lambda O:Y@O-O@Y;T=S[0].T@S[1]+S[1].T@S[0];A=ad(ad(T))
    if r>0: w2=max(w2,np.linalg.norm(A,2)/(24*r**2));w4=max(w4,np.linalg.norm(ad(ad(A)),2)/(1248*r**4))
rep('norm of the second commutator divided by its bound',w2,w2<=1);rep('norm of the fourth commutator divided by its bound',w4,w4<=1);rep('one hundredth of the bound for the second one',100*w2,100*w2<=1,True)
# 2 star of six bonds with factors t in [-1,1]
s=[low(i,7) for i in range(7)];I=np.eye(128);sg=[I-2*x.T@x for x in s];TT=[s[0].T@s[i]+s[i].T@s[0] for i in range(1,7)];ZZ=[sg[0]@sg[i] for i in range(1,7)]
top=lambda t:np.linalg.eigvalsh(sum(2*TT[i]-t[i]*ZZ[i] for i in range(6)))[-1]
m=max(top(t) for t in list(rng.uniform(-1,1,(60,6)))+[np.r_[np.ones(k),-np.ones(6-k)] for k in range(7)])
rep('star: largest eigenvalue of sum(2T-t sg sg)',m,m<=8+1e-10);rep('star with 7.9 in the place of 8',m,m<=7.9,True);e=np.linalg.eigvalsh(sum(TT))[-1];rep('star: largest eigenvalue of sum T, squared',e*e,abs(e*e-12)<1e-9)
# 3 weights of the trial states (Section 6), a = 14, windows with half sides between a and 1.05 a, all eight tilings
a=14;f1=lambda z,l,r:np.where((z>-l)&(z<r),np.cos(pi*z/2/np.where(z<0,l,r)),0.)
W1=W2=W3=0
for lr in ([(14,14)]*3,[(14,15),(15,14),(14,14)]):
    z=np.arange(-20,20).astype(float);ph=[f1(z,*x)**2 for x in lr];ce=[f1(z+.5,*x)**2 for x in lr];N=np.prod([p.sum() for p in ph]);A=B=C=0
    for par in itertools.product((0,1),repeat=3):
        mi=[]
        for p,q in zip(ph,par):
            v=np.roll(p,-q).reshape(-1,2).min(1).repeat(2);mi.append(np.roll(v,q))
        al=np.einsum('i,j,k->ijk',*mi);A+=(np.einsum('i,j,k->ijk',*ph)-al).sum()/8/N*a
        for j in range(3):
            up=np.roll(al,-1,j);cc=[ce[i] if i==j else ph[i] for i in range(3)];B+=abs(np.einsum('i,j,k->ijk',*cc)-np.maximum(al,up)).sum()/8/N*a;C+=(al-np.minimum(al,up)).clip(0).sum()/8/N*a
    W1,W2,W3=max(W1,A),max(W2,B),max(W3,C)
rep('sites: a*sum(phi^2-alpha)/N, bound 3',W1,W1<=3);rep('bonds: a*sum|phi(b)^2-beta|/N, bound 18',W2,W2<=18);rep('trial: a*sum(alpha-beta\')/N, bound 6',W3,W3<=6);rep('sites with bound 1.5',W1,W1<=1.5,True)
# 4 measurement window: autocorrelation, tail, mean of |k|
v1=v2=0;tl=0;mk=0
for D in (1600,2000):
    c=np.arange(1,D+1);f=np.cos(pi*(c-(D+1)/2)/D);n=(f*f).sum();v1=max(v1,abs(n-D/2),abs(f.sum()-1/np.sin(pi/2/D)));g=np.correlate(f,f,'full')[D-1:]/n;u=pi*np.arange(D)/D
    v2=max(v2,(1-u*u/2-g).max(),(g-(1-u*u/2+u**3/3/pi+1.001*u*pi/6/D**2+u**4/24)).max());M=2**17;k=2*pi*np.arange(M)/M;F=abs(np.fft.fft(f,M))**2/n/M;ka=np.minimum(k,2*pi-k);mk=max(mk,sqrt(3*(F*ka**2).sum())*D/pi)
    for K in (20*pi/D,60*pi/D,.4,1.,2.): tl=max(tl,F[ka>=K].sum()*(D*K)**3)
rep('window: sums of f and f^2',v1,v1<1e-8);rep('window: bounds of the autocorrelation, largest violation',v2,v2<1e-12);rep('tail times (D kappa)^3, bound 8.5',tl,tl<=8.5);rep('tail with bound 4',tl,tl<=4,True);rep('mean of |k| times D/pi, bound 1.8',mk,mk<=1.8)
# 5 spectral gap of the window form, one dimension
def gap(l,r):
    z=np.arange(-l+1,r).astype(float);p=f1(z,l,r);n=len(z);L=np.zeros((n,n));w=p[1:]*p[:-1]
    for i in range(n-1): L[i,i]+=w[i];L[i+1,i+1]+=w[i];L[i,i+1]-=w[i];L[i+1,i]-=w[i]
    e=np.linalg.eigvalsh(L/p[:,None]/p[None,:]);return e[1]
gm=min(gap(l,r)*40**2/pi**2 for l in (40,41,42) for r in (40,41,42));rep('gap times a^2/pi^2, bound .65',gm,gm>=.65);rep('gap with .72',gm,gm>=.72,True)
# 6 the integral I
for n in (3000,4500):
    y,wt=np.polynomial.legendre.leggauss(400);y=(y+1)/2;t=n*(y/(1-y))**2;dt=wt/2*2*n*y/(1-y)**3;x=(2*n+12*t)/6;I0=np.where(x<1e6,ive(0,np.minimum(x,1e6)),(1+1/(8*x)+1/x**2)/np.sqrt(2*pi*x));J=(dt*t**-.5*I0**3).sum()/sqrt(pi)
    r=J/(3/(2*pi*pi*n));rep('n=%d: integral divided by 3/(2 pi^2 n), bound 1+4e-4'%n,r,1<r<=1+4e-4)
    L=1e6;ex=.02*3/L+3*np.log(L)/L**2+1/(1e-11**.5/L*L**3);rep('n=%d: torus correction relative to it'%n,ex/(3/(2*pi*pi*n)),1+4e-4+ex/(3/(2*pi*pi*n))<=1.02)
# 7 derivatives of powers of M
b1=b2=0
for _ in range(4000):
    ze=rng.uniform(-1,1,3);al=2*abs(ze).sum()+rng.exponential(.3)*rng.integers(0,2);p=rng.uniform(-pi,pi,3);M=al+.3-2*(ze*np.cos(p)).sum();gr=2*ze*np.sin(p);la=2*(ze*np.cos(p)).sum()
    b1=max(b1,sqrt((gr**2).sum()/4/M));b2=max(b2,abs(la/4/M-3/16*(gr**2).sum()/M**2)*.3)
rep('|grad M^(1/2)|, bound 1',b1,b1<=1);rep('m0 |Laplace M^(1/4)|/M^(1/4), bound 2.25',b2,b2<=2.25)
# 8 moments of the kernel of q^k exp(-t w)
N=48;p=2*pi*np.arange(N)/N;y=np.fft.fftfreq(N,1/N);P=np.meshgrid(p,p,p,indexing='ij',sparse=True);Yy=np.meshgrid(y,y,y,indexing='ij',sparse=True);q=(1+sum(np.cos(z) for z in P)/3)/2;w=sum(np.sin(z)**2 for z in P);R2=sum(z*z for z in Yy);er=0;mx=0
for k,t in ((6,0),(0,1.5),(6,1.5)):
    K=np.fft.ifftn(q**k*np.exp(-t*w)).real;m2,m4=(K*R2).sum(),(K*R2**2).sum();a2,a4=k/2,k/2+k*max(k-1,0)*5/12;s2,s4=6*t,24*t+60*t*t
    er=max(er,abs(m2-a2-s2));mx=max(mx,m4/(a4+s4+6*a2*s2));er=max(er,abs(m4-a4-s4) if a2*s2==0 else 0)
rep('second and fourth moments, error',er,er<1e-8);rep('fourth moment of the product divided by its bound',mx,mx<=1+1e-9)
# 9 walk with phases: sum over x of E|phi_x exp(i Phi)-phi_Y|^2 against its bound (divergence free field, support of phi inside)
a=9;n=12;N=2*a+2*n+4;z=np.arange(N)-N//2;ph=np.einsum('i,j,k->ijk',*[f1(z.astype(float),a,a)]*3);NQ=(ph**2).sum();r9=0
for amp in (0.,.05,.3):
    K=rng.normal(size=(3,N,N,N))*amp;d=lambda F,i:F-np.roll(F,1,i);A=[d(K[2],1)-d(K[1],2),d(K[0],2)-d(K[2],0),d(K[1],0)-d(K[0],1)]   # lattice curl: divergence zero
    dv=sum(A[i]-np.roll(A[i],1,i) for i in range(3));assert abs(dv).max()<1e-9
    v=ph.astype(complex)
    for _ in range(n):
        hv=sum(np.exp(1j*A[i])*np.roll(v,-1,i)+np.roll(np.exp(-1j*A[i])*v,1,i) for i in range(3));v=(v+hv/6)/2
    left=2*NQ-2*(ph*v).sum().real;ep=sqrt(sum((x**2).sum() for x in A)/NQ);r9=max(r9,left/NQ/(pi/2/a*sqrt(n/2)+ep*sqrt(n/6))**2)
rep('walk with phases, left side divided by its bound',r9,r9<=1);rep('one half of that bound',2*r9,2*r9<=1,True)
# 10 the cube of momenta |k_i|<=kappa
w=9
for _ in range(20000):
    p=rng.uniform(-pi,pi,3)*rng.choice([.05,.3,1]);om=1-np.cos(p).mean();el=np.arccos(max(1-om,-1));ka=el*rng.uniform(0,1);k=rng.choice([-1,1],3)*ka if rng.random()<.5 else rng.uniform(-ka,ka,3);w=min(w,(1-np.cos(p-k).mean())/2-(1-np.cos(el-ka))/6)
rep('1-q(p-k) minus its bound, minimum',w,w>=-1e-12)
# 11 sums over the three directions against the constants of the certificate
rep('first term of C7: 3*77.2 against 288',3*77.2,3*77.2<=288);rep('second term: 3*144 against 613',3*144,432<=613);rep('e1, order K1^-2: 5.6 against 11',5.6,5.6<=11);rep('e1, order K1^-3: 11.8 against 45',11.8,11.8<=45)
print('all as expected' if all(ok) else 'PROBLEM',len(ok))
