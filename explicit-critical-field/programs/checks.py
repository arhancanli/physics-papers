# Side checks in floating point, written separately from the three programs for the certificate: cover of the plane of (mu,rho) by the rectangles, trial energies,
# range of the chemical potential, two copies with an explicit translate, constants at the end of the proof.
import numpy as np,itertools,os
from math import pi,sqrt,log
C=os.path.dirname(os.path.abspath(__file__));rng=np.random.default_rng(11)
def load(name):
    t=iter(open(os.path.join(C,'designs_%s.txt'%name)).read().split());g=lambda n:[float(next(t)) for _ in range(n)]
    row=g(10);tr=[g(3) for _ in range(int(next(t)))];nk=int(next(t));g(nk);nb=int(next(t));g(2*nb);D=[]
    for _ in range(int(next(t))):
        e=g(4);nc=int(next(t));g(nk);g(nb);D.append((e,[g(4) for _ in range(nc)]))
    return row,tr,D
print('--- 1 cover of (mu,rho) by rectangles; every gap must be impossible: Gl > min(rho,1/sqrt12)+1e-7 at all points (bilinear: corners)')
for name,want in (('half',[(0,0)]),('quarter',[(-4.7125,-1.5149),(1.5149,4.7125)]),('wide',[(-4.7125,4.7125)])):
    row,tr,D=load(name);a,sl,n1,Df,K1=row[:5];mp=2.1*a+2*n1+3;eps=sqrt(27*mp*mp*sl/(4*.05)/.2);err=55/a+eps**2/2
    R=[r for d in D for r in d[1]];S=sorted({(round(r[0],9),round(r[1],9)) for r in R});bad=0;close=9;gaps=0
    empty=0
    for lo,hi in want:      # strips without any rectangle must be impossible as a whole: they are added here with width 0.05
        x=lo
        while x<hi-1e-12:
            c=[s for s in S if s[0]<=x+1e-9 and s[1]>x+1e-9]
            if c: x=max(s[1] for s in c)
            else: y=min([x+.05,hi]+[s[0] for s in S if s[0]>x+1e-9]);S.append((x,y));empty+=1;x=y
    for s in S:
        iv=sorted((r[2],r[3]) for r in R if abs(r[0]-s[0])+abs(r[1]-s[1])<1e-6);x=0.;holes=[]
        for u,v in iv:
            if u>x+1e-12: holes.append((x,u))
            x=max(x,v)
        if x<.5-1e-12: holes.append((x,.5))
        for u,v in holes:
            gaps+=1;n=max(1,int(np.ceil((v-u)/.0005)));e=np.linspace(u,v,n+1)
            for r1,r2 in zip(e[:-1],e[1:]):
                G=max(min((k+m*nu-m*r-err)/6 for m in s for r in (r1,r2)) for _,k,nu in tr);d=G-min(r2,1/sqrt(12));close=min(close,d);bad+=d<=1e-7
    print(name,'strips',len(S),'of them without rectangles',empty,'rectangles',len(R),'gaps',gaps,'not excluded pieces',bad,'smallest distance %.2e'%close)
print('--- 2 trial energies: own mean field on the cube; stated e(mu)=k+mu nu must not exceed the value of an explicit state')
st=np.arange(256);low=[]
for i in range(8):
    M=np.zeros((256,256));o=(st>>i)&1==1;M[st[o]-(1<<i),st[o]]=1;low.append(M)
num=sum(((st>>i)&1) for i in range(8)).astype(float);intra=[(i,i|1<<j) for i in range(8) for j in range(3) if not i>>j&1];Tin=sum(low[a].T@low[b]+low[b].T@low[a] for a,b in intra);wst=-9
for mu,k,nu in load('half')[1]:
    v=.4
    for _ in range(200):
        w,Uv=np.linalg.eigh(-Tin-mu*np.diag(num)-3*v*sum(x+x.T for x in low));x=np.abs(Uv[:,0]);v=x@(low[0]@x)
    e=(x@Tin@x+12*2*v*v)/8+mu*(x@(num*x))/8;wst=max(wst,k+mu*nu-e)
print('largest stated minus own %.2e (must be below about 1e-6)'%wst)
print('--- 3 chemical potential at density 1/4 from the 2x3x3 cluster, own Lanczos')
import scipy.sparse as sp,scipy.sparse.linalg as sl_
s=list(itertools.product(range(2),range(3),range(3)));B=[(i,j) for i in range(18) for j in range(i+1,18) if sum(abs(p-q) for p,q in zip(s[i],s[j]))==1];lam=[0.]
for M in range(1,10):
    c=np.array(list(itertools.combinations(range(18),M)));b=np.sort((1<<c).sum(1));r=[];q=[]
    for i,j in B:
        o=np.nonzero(((b>>i)^(b>>j))&1)[0];r.append(o);q.append(np.searchsorted(b,b[o]^(1<<i|1<<j)))
    A=sp.csr_matrix((np.ones(sum(map(len,r))),(np.concatenate(r),np.concatenate(q))),shape=(len(b),)*2);lam.append(float(sl_.eigsh(A,k=1,which='LA',tol=1e-12)[0][0]) if len(b)>20 else float(np.linalg.eigvalsh(A.toarray())[-1]))
full=np.array([lam[min(m,18-m)] for m in range(19)]);x=4.5;hull=max((full[i]*(j-x)+full[j]*(x-i))/(j-i) for i in range(5) for j in range(5,19));u=3*hull/33;tr=load('half')[1]
print('bonds',len(B),'6G(1/4) <= %.6f'%u,'mu in [%.5f, %.5f]'%(max((k-u)/(.25-nu) for _,k,nu in tr if nu<.24),min((u-k)/(nu-.25) for _,k,nu in tr if nu>.26)))
x=1.8;hull=max((full[i]*(j-x)+full[j]*(x-i))/(j-i) for i in range(2) for j in range(2,19));u=3*hull/33;print('density 1/10: mu in [%.4f, %.4f]'%(-u/.1,min((u-k)/(nu-.1) for _,k,nu in tr if nu>.13)))
print('--- 4 copy 2 = explicit TRANSLATE of state and field on a ring of 5')
n=5;d=32;st=np.arange(d);S=[]
for i in range(n):
    M=np.zeros((d,d));o=(st>>i)&1==1;M[st[o]-(1<<i),st[o]]=1;S.append(M)
Id=np.eye(d)
def ham(A,mu): 
    H=-mu*sum(x.T@x for x in S)+0j
    for i in range(n): T=np.exp(1j*A[i])*S[i].T@S[(i+1)%n];H-=T+T.conj().T
    return H
def shift(psi,t):  # site i -> i+t
    out=np.zeros_like(psi)
    for c in range(d): out[sum(((c>>i)&1)<<((i+t)%n) for i in range(n))]=psi[c]
    return out
w1=w2=w3=0;wK=9;wJ=9;wc=9
for trial in range(4):
    mu=rng.uniform(-.6,.6);A=rng.uniform(-.8,.8,n);e0=np.linalg.eigvalsh(ham(np.zeros(n),mu))[0];H=ham(A,mu);ev,V=np.linalg.eigh(H+1e-10*sum(x.T@x for x in S));psi=V[:,0];E=(psi.conj()@H@psi).real
    phi=rng.uniform(.2,1,n);f=np.array([rng.uniform(.4,1),1.,rng.uniform(.4,1)]);h=np.array([1.,rng.uniform(-.4,.4),rng.uniform(-.2,.2)]);nc=len(f)
    def UD(A,phi): return [phi[i]*np.exp(-.5j*A[i])*S[i] for i in range(n)],[phi[i]*np.exp(.5j*A[i])*S[(i+1)%n] for i in range(n)]
    def fil(X): return [h[0]*X[i]+sum(h[k]/2*(X[(i+k)%n]+X[(i-k)%n]) for k in (1,2)) for i in range(n)]
    U1,D1=UD(A,phi);XX=CC=YY=0
    for t in range(n):
        At=np.roll(A,t);pt=np.roll(phi,t);Ht=ham(At,mu);psit=shift(psi,t);w3=max(w3,np.linalg.norm(Ht@psit-E*psit));U2,D2=UD(At,pt);Psi=np.outer(psi,psit)
        U1h,D1h,U2h,D2h=map(fil,(U1,D1,U2,D2))
        def ap(Ua,Da,Ub,Db,r):
            o=0
            for c in range(nc):
                i=(r+c)%n
                for a,b in ((Ua[i].conj().T,Db[i]),(Da[i],Ub[i].conj().T)): o=o+1j*f[c]*(a@Psi@b.T)-1j*f[c]*(a.conj().T@Psi@b.conj())
            return o
        for r in range(n):
            y=ap(U1h,D1h,U2h,D2h,r);w=ap(U1,D1,U2,D2,r);XX+=np.vdot(y,w).real;YY+=np.vdot(y,y).real;CC+=.25*(np.vdot(y,H@y+y@Ht.T)-2*E*np.vdot(y,y)).real
        if trial<2:   # two copies in A and its translate, arbitrary mixing angles: lowest eigenvalue against 2 E_mu(0)
            K=np.kron(H,Id)+np.kron(Id,Ht)
            for i in range(n):
                th=rng.uniform(-1.5,1.5);j=(i+1)%n;T1=np.exp(1j*A[i])*np.kron(S[i].T@S[j],Id)+np.exp(1j*At[i])*np.kron(Id,S[i].T@S[j]);Tp=1j*np.exp(.5j*(A[i]+At[i]))*(np.kron(S[i].T,S[j])+np.kron(S[j],S[i].T));K=K+(1-np.cos(th))*(T1+T1.conj().T)-np.sin(th)*(Tp+Tp.conj().T)
            wK=min(wK,np.linalg.eigvalsh(K)[0]-2*e0)
    p=2*pi*np.arange(n)/n;F=lambda O,q:sum(np.exp(-1j*q*i)*O[i] for i in range(n));R=H-E*np.eye(d);m=np.zeros((4,n,2,2),complex)
    for k in range(n):
        O=[F(U1,p[k]),F(D1,p[k])];x=[o@psi for o in O];z=[o.conj().T@psi for o in O]
        for i in range(2):
            for j in range(2): m[0,k,i,j]=np.vdot(x[i],x[j]);m[1,k,i,j]=np.vdot(z[j],z[i]);m[2,k,i,j]=np.vdot(z[j],R@z[i]);m[3,k,i,j]=np.vdot(x[i],R@x[j])
    T=lambda a,b:(a[0,0]*b[1,1]+a[1,1]*b[0,0]-2*(a[0,1]*b[0,1])).real
    hh=h[0]+h[1]*np.cos(p)+h[2]*np.cos(2*p);g=lambda k,l:abs(sum(f[c]*np.exp(1j*(p[k]-p[l])*c) for c in range(nc)))**2;P=list(itertools.product(range(n),repeat=2))
    X2=sum(2*g(k,l)*hh[k]*hh[l]*T(m[0,k],m[1,l]) for k,l in P)/n**2;C2=sum(.5*g(k,l)*hh[k]**2*hh[l]**2*(T(m[0,k],m[2,l])+T(m[3,k],m[1,l])) for k,l in P)/n**2
    w1=max(w1,abs(X2/XX-1));w2=max(w2,abs(C2/CC-1));wJ=min(wJ,min(T(m[0,k],m[0,l])-4*m[0,k,0,1].imag*m[0,l,0,1].imag for k,l in P))
print('translate is a ground state in the translated field: error %.1e; averaged gain, rel. error %.1e; averaged cost, rel. error %.1e; T>=4JJ\' min %.3g; K(U)-2E(0) min %.4f'%(w3,w1,w2,wJ,wK))
print('--- 5 constants at the end of the proof, corner term with its excess')
for name,sur in (('half',1.9e-4),('quarter',4.1e-4),('wide',2.3e-4)):
    a,sl,n1,Df,K1,nst,mm=load(name)[0][:7];lam=sqrt(sl*.95*.449)/.025;sg=sl/lam;kap=nst/2*(1-nst/2);Cr=(.5+4/(4/3))/(4/3);ga=.65*pi**2/a**2;Cf=Cr*.05+.05*.25/min(.02*ga-sg,sg*19)
    Wmin=1e-3*.0245*2*pi*1e6;small=(12+mm)/(4*nst*1e18)+kap*1e-11/1e12*1e18/4;tau=80.;x=np.exp(-tau*np.sin((np.arange(4096)+.5)*pi/4096)**2).mean()**3;al=3.4642+mm;t=sqrt(al/(24*kap));RX=.5*sqrt(6*al/kap)*x
    print(name,'lam %.3e lam*Cf+1/20 = %.4f | text: s kap 1e-4 = %.2e, with the factors .9*.8: %.2e, with the surplus: %.2e | (e_ref+kap zeta V/4)/W %.1e | RX %.4f slack 3%% %.1e corner excess (sig2=1000) %.1e'%(lam,lam*Cf+.05,.1*kap*1e-4,.072*kap*1e-4,.072*kap*(1e-4+sur),small/Wmin,RX,.03*RX,1000*27*1.03*243**3*sl/(2*kap*t)))
