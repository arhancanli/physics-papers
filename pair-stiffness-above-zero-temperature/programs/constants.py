# The constants of Theorems 1 and 2 with interval arithmetic (mpmath): kap_M, the order bound B(T), c(T), and the smallest eigenvalue of the magnetic Laplacian.
from mpmath import iv,mp,mpf
from common import *
iv.dps=25; mp.dps=25
lo=lambda x:mp.make_mpf(x._mpi_[0]); hi=lambda x:mp.make_mpf(x._mpi_[1])
w=mp.sqrt(6)/(192*mp.pi**3)*mp.gamma(mpf(1)/24)*mp.gamma(mpf(5)/24)*mp.gamma(mpf(7)/24)*mp.gamma(mpf(11)/24); W3=iv.mpf([w-mpf(10)**-18,w+mpf(10)**-18])
check(abs(w-mpf('0.25273100985866'))<1e-13,"Watson's integral %s"%mp.nstr(w,14))
def below(M,k):                                                               # is every eigenvalue of S^1S'^1+S^2S'^2 (spins j1,j2 <= M/2) below k? all pivots of k - matrix positive
    for a in range(M,-1,-2):
        for b in range(a,-1,-2):
            for tot in range(0,a+b+1):
                st=[i for i in range(a+1) if 0<=tot-i<=b]; d=None
                for n,i in enumerate(st):
                    o2=iv.mpf(i*(a-i+1)*(tot-i+1)*(b-tot+i))/4 if n else 0     # (square of the matrix element between i-1 and i)
                    d=iv.mpf(k)-(o2/d if n else 0)
                    if not lo(d)>0: return False
    return True
KA={}
for M,k in ((3,'2.8028'),(4,'4.6905'),(5,'7.0813'),(6,'9.9743'),(8,'17.2637')):
    check(below(M,k) and not below(M,mpf(k)-mpf('.0001')),"kap_%d between %s-.0001 and %s"%(M,k,k)); KA[M]=iv.mpf(k)
def s_of(q,up):
    a,b=mpf(0),q+2
    for _ in range(90):
        m=(a+b)/2
        if m*mp.tanh(m)<q: a=m
        else: b=m
    return b+mpf(10)**-20 if up else a-mpf(10)**-20
def phi(N,q):                                                                 # lower bound of phi_N at q (phi_N decreases, s is bounded from above)
    s=iv.mpf(s_of(q,True)); return sum(iv.mpf(q)/(s*s+(iv.pi*k)**2) for k in range(-N,N+1))
def B(M,J,T1,T2,N,wat=None):                                                  # lower bound of B on [T1,T2]: phi at T1, the rest at T2 (T in units of t)
    T=iv.mpf(T2); e=iv.mpf(M*M)/8-T/24*((2*M+5)*iv.log(2)+iv.log(1+iv.mpf(4)**(M+4)*iv.exp(-iv.mpf(J)/T)))
    if lo(e)<=0: return mpf(-99)
    p0=1-2*e/KA[M]; a=(2*N+1)*T/2; G=iv.mpf(lo(e*phi(N,hi(3/iv.mpf(T1))))); w=wat or W3
    if lo(G-w*a)<=0: return mpf(-99)
    return lo(G*G-w*((1+2*p0)*a*a+2*a*G))
def best(M,J,T1,T2,wat=None): return max(B(M,J,T1,T2,N,wat) for N in range(0,min(60,int(1.6/float(T2))+3)))
c=lambda M,b,T:lo(8*iv.mpf(b)/(iv.mpf(T)+KA[M]))
fl=lambda x:"%d.%03d"%divmod(int(mp.floor(x*1000)),1000) if x>=0 else "negative"                  # rounded down to three decimals
for M,J,Ts in ((5,40,('0.1','0.5','1','1.5','2','2.5')),(4,30,('0.1','1.2')),(6,60,('0.1','3.8')),(8,100,('0.1','6.2'))):
    for T in Ts:
        x=mpf(T); b=best(M,J,x,x); cc=c(M,b,x); check(cc>0,"M=%d T=%s t: B >= %s, c/t >= %s, upper constant 2 kap <= %.4f"%(M,T,fl(b),fl(cc),2*hi(KA[M])))
for M,J,T0 in ((5,40,mpf('2.5')),(4,30,mpf('1.2')),(6,60,mpf('3.8')),(8,100,mpf('6.2'))):
    n=160; g=[mpf('.05')*(T0/mpf('.05'))**(mpf(i)/n) for i in range(n+1)]; g[-1]=T0; m=min(c(M,best(M,J,g[i],g[i+1]),g[i+1]) for i in range(n)); check(m>0,"M=%d: c(T) >= %s t for every T from t/20 to %s t"%(M,fl(m),mp.nstr(T0,3)))
check(best(5,40,mpf('2.8'),mpf('2.8'))<0,"control, must fail: M=5, T=2.8 t gives no order"); check(best(5,40,mpf(50),mpf(50))<0,"control, must fail: T=50 t"); check(best(3,40,mpf('.5'),mpf('.5'))<0 or best(3,40,mpf('1'),mpf('1'))<0,"control: M=3 fails at T = .5 t or t")
def wat2(L,d):                                                                # lattice sum over p != 0
    k=2*np.pi*np.arange(L)/L; E=2*(1-np.cos(k)); s=E if d==1 else E[:,None]+E[None,:]; s=s.ravel(); return float((1/s[1:]).sum()/L**d)
r=[float(best(5,40,mpf('.5'),mpf('.5'),iv.mpf(wat2(L,2)))) for L in (8,64,512)]; check(r[-1]<0,"control, must fail: two dimensions, T=.5t, B = %s for L = 8, 64, 512"%["%.2f"%x for x in r])
check(float(best(5,40,mpf('.5'),mpf('.5'),iv.mpf(wat2(64,1))))<0,"control, must fail: one dimension")
# uniform flux 2b per face, torus of side L (plane): smallest eigenvalue of the covariant Laplacian of charge 2
def low(L,k,ch=2):
    b=2*np.pi*k/L**2*ch; D=np.zeros((L*L,L*L),complex)
    for x in range(L):
        for y in range(L):
            i=x*L+y
            for j,a in (((x+1)%L*L+y,-b*L*y if x==L-1 else 0.),(x*L+(y+1)%L,b*x)): D[i,j]-=np.exp(1j*a); D[j,i]-=np.exp(-1j*a)
    return np.linalg.eigvalsh(D+4*np.eye(L*L))[0],b
r=[low(24,k) for k in (1,2,4,8)]; check(all(.9*b<=e<=b*(1+1e-9) for e,b in r),"smallest eigenvalue / flux 2b = %s for 2b = %s"%(["%.4f"%(e/b) for e,b in r],["%.3f"%b for e,b in r]))
end()
