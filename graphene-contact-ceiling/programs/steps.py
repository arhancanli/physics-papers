# The steps of the proofs at random points, the constant kappa with interval arithmetic, a dense solve of whole strips, finite width
from common import *
import mpmath as mp
rng=np.random.default_rng(3)
def dense(M,k,W1,W2,r,direc):
    h,V=chain(np.array([k]),direc); X=np.zeros((2*M,2*M),complex)
    for j in range(M):
        X[2*j:2*j+2,2*j:2*j+2]=h[0,0]
        if j<M-1: X[2*j:2*j+2,2*j+2:2*j+4]=V; X[2*j+2:2*j+4,2*j:2*j+2]=V.T
    A=np.zeros_like(X);B=A.copy(); A[:2*r,:2*r]=W1;B[-2*r:,-2*r:]=W2; G=inv(-X-A-B); return tr2(1j*(A-H(A))@G@(1j*(B-H(B)))@H(G))
w=0
for direc in ('across','along'):
    for i in range(40):
        r=1+i%2; WL,WR=contact(rng,1,'mag',r),contact(rng,1,'mag',r); k=np.array([(2*PI/3 if direc=='across' else 0)+rng.normal()*.05]); a=trans(30+i%3,k,WL(k),WR(k),r,direc)[0][0,0]; w=max(w,abs(a-dense(30+i%3,k[0],WL(k)[0,0],WR(k)[0,0],r,direc)))
test('80 strips: recursion and dense solve',w<1e-8,'%.1e'%w)
iv=mp.iv; iv.dps=30; g=lambda x:(iv.log((1+x)/(1-x))/2)*(3*x*x-1)-3*x      # artanh x = 3x/(3x^2-1)
mp.mp.dps=30; lo,hi=mp.mpf('0.6'),mp.mpf('0.999')
for _ in range(70):
    m=(lo+hi)/2; lo,hi=(m,hi) if g(iv.mpf(m)).b<0 else (lo,m)
x=iv.mpf([lo,hi]); K=2*x*x/(3*x*x-1); print('interval arithmetic: x in',mp.nstr(x,16),' kappa in',mp.nstr(K,16)); test('kappa',K.a>mp.mpf('1.07382874') and K.b<mp.mpf('1.07382875') and g(iv.mpf(lo)).b<0<g(iv.mpf(hi)).a)
v=np.arange(-30,30,.02)+.003; dv=.02; I=lambda f:f.sum()*dv; w=np.array([0,0,-9.,-9.])
for i in range(300):
    xl,xr=rng.uniform(-1.4,1.4,2); s=xl+xr; C=np.cos(xl)*np.cos(xr); T=2*C/(np.cosh(2*v)+np.cos(s)); phi=C*s/np.sin(s); q=2*(1-s/np.tan(s))/s**2
    w=np.maximum(w,[abs(I(T)-2*phi),abs(I(T*T)-2*phi**2*q),phi-1,phi*q-2/3])
test('Theorems 1 and 2, 300 pairs of phases',w[0]<1e-8 and w[1]<1e-8 and w[2]<=0 and w[3]<=0,'integrals %.1e %.1e, largest phi-1 %.1e, largest phi q-2/3 %.1e'%tuple(w))
def rz(tr=True):
    X=(rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)))*np.exp(rng.normal()); A=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)); A=(A+H(A))*np.exp(rng.normal()); Y=X@H(X)
    if tr: Y=(Y+TAU@Y.T@TAU)/2; A=(A+TAU@A.T@TAU)/2
    return Y+1j*A
def Vint(q,q1,g,rho): p=4*np.cosh(v)**2; return I((p*(2*g+q+q1)+rho**2-q*q1)/(p*p+2*g*p+rho**2))
d=np.full(8,-9.); p4=4*np.cosh(v)**2; E=np.zeros((len(v),2,2)); E[:,0,0]=np.exp(v); E[:,1,1]=np.exp(-v); top=0
for i in range(600):
    Z,Y=rz(),rz(); Q=(Z+H(Z))/2; P=(Y+H(Y))/2; N=Z+E@Y@E; Ni=inv2(N); T=4*tr2(Q@Ni@E@P@E@H(Ni)); dl=Z[0,0]*Y[0,0]
    dN=np.linalg.det(N)/dl; dM=np.linalg.det(H(Z)*-1+E@Y@E)/(-np.conj(Z[0,0])*Y[0,0]); i0=len(v)//2; z=(dN-p4)[i0]; p0=-(dM-p4)[i0].real; h1=(dM-p4)[i0].imag**2; g=z.real; rho=abs(z); S=p4*p4+2*g*p4+rho**2
    c=4*np.sqrt(abs(np.linalg.det(Q)*np.linalg.det(P)))/abs(dl); f=p0**2+h1-rho**2-c*c; J=I(T); top=max(top,J/4); scale=1+p0**2+rho**2+c*c
    s4=abs(4+z); b=[abs(T-(2*(g+p0)*p4-f)/S).max(),abs(dN-p4-z).max()/p4.max(),(2*c*rho-f)/scale]; p0n=p0 if p0>=c+rho else c+rho
    q,q1,qm=p0n+c,p0n-c,4+s4; b+=[(q-qm)/scale,J-Vint(q,q1,g,rho),Vint(q,q1,g,rho)-max(Vint(q,q,g,rho),Vint(rho,rho,g,rho),Vint(qm,rho,g,rho)),J/4-KAPPA]
    y=np.arcsinh(np.sqrt(z+0j)/2); B=abs(y.imag); b+=[abs(Vint(qm,rho,g,rho)-(4*B/np.tan(B) if B>1e-9 else 4))]; d=np.maximum(d,b)
test('Theorem 3, steps 1 to 6, 600 pairs of contacts',d[0]<1e-6 and d[1]<1e-8 and max(d[2:7])<1e-7 and d[7]<1e-5,'errors %.0e %.0e; violations (negative = none) %.0e %.0e %.0e %.0e; last step %.0e; largest sigma %.4f x 4/pi'%(d[0],d[1],d[2],d[3],d[4],d[5],d[7],top))
w=0
for q in np.exp(rng.uniform(-3,6,50)): X=np.sqrt(q/(q+4)); w=max(w,abs(I(4*p4*q/(p4+q)**2)/4-(X*X+X*(1-X*X)*np.arctanh(X))))
test('step 5, 50 values of q',w<1e-9,'%.1e'%w)
J2=np.ones((2,2)); r=1/29.09; X=I(4*tr2(inv2((J2+1e-7*np.eye(2))[None])@inv2(inv2((J2+1e-7*np.eye(2))[None])+E@(r*J2)@E)@E@(r*J2)@E@H(inv2(inv2((J2+1e-7*np.eye(2))[None])+E@(r*J2)@E))))/4
test('the contact of Theorem 3 that comes close to the ceiling',KAPPA-1e-5<X<KAPPA+1e-7,'%.7f'%X); control('kappa replaced by 1.0738',X<=1.0738)
print('strip of finite width, matched contacts, sigma/(4/pi): W/L | smooth edges q=(n+1/2)pi/W | metallic armchair edges q=n pi/W')
r=[]
for a in (1,2,3,4,6): n=np.arange(-400,400); f=lambda q:(1/np.cosh(np.clip(q/a,-300,300))**2).sum()/a*PI/2; r.append((f((n+.5)*PI),f(n*PI))); print('  %d  %.4f  %.4f'%(a,*r[-1]))
test('from W = 3L on the edges change sigma by less than 0.4 per cent',max(abs(x-1) for y in r[2:] for x in y)<4e-3); control('the same for W = L',max(abs(x-1) for x in r[0])<4e-3)
print('examples of the law: sigma, F_eq, 1-(pi/6) sigma')
for s in (1.2,1.1,1.0,.8,.6):
    lo,hi=1e-9,PI/2-1e-9
    for _ in range(80): m=(lo+hi)/2; lo,hi=(m,hi) if LIM*m/np.tan(m)>s else (lo,m)
    print('  %.1f  %.3f  %.3f   noiseless series resistor behind matched contacts: F = %.3f'%(s,1-(1-2*lo/np.tan(2*lo))/np.tan(lo)/(2*lo),1-PI/6*s,(s/LIM)**2/3))
finish()
