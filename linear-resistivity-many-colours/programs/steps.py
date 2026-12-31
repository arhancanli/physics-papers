# Single steps of the proof, floating point. Each test prints one line; CONTROL lines must be refused; the last line is RESULT ok.
import math, sys, resource
import numpy as np
from math import lgamma, gamma, pi
bad=0
def test(name,ok,info=''):
    global bad; print(('ok    ' if ok else 'FAIL  ')+name+' '+info); bad+=(not ok)
def control(name,holds,info=''):
    global bad; print('CONTROL '+name+(': ACCEPTED ' if holds else ': refused ')+info); bad+=bool(holds)
rng=np.random.default_rng(5); z3=1.2020569031595942
# 1. thermal integrals of the coefficient
u=(np.arange(400000)+.5)/400000*40; I=2*np.sum(np.tanh(u)/(u*np.cosh(u)**2))*(40/400000)/8
test('I_c = 7 zeta(3)/(4 pi^2)',abs(I-7*z3/4/pi**2)<1e-8,'%.8f'%I)
y=np.linspace(-90,90,360001); e=0
for x in (.3,2.,7.): e=max(e,abs(np.sum(np.cosh(x/2)/(np.cosh(y/2)*np.cosh((x-y)/2)))*(y[1]-y[0])-2*x/math.tanh(x/2)))
test('collision integral = 2 x coth(x/2)',e<1e-8,'error %.0e'%e)
# 2. sine coefficients c_s(n) = int_0^1 sin(pi x)^s sin((2n+1) pi x) dx
def c(s,n):
    n=np.atleast_1d(n).astype(float); g=np.array([math.exp(lgamma(k+(1-s)/2)-lgamma(k+(3+s)/2)) for k in n])
    return 2**(-s)*gamma(s+1)*math.cos(pi*s/2)/pi*g
t=np.linspace(-6,6,24001); X=.5*(1+np.tanh(pi/2*np.sinh(t))); d=np.exp(-2*np.abs(pi/2*np.sinh(t))); near=d/(1+d)      # distance to the nearer end
wt=.5*pi/2*np.cosh(t)/np.cosh(pi/2*np.sinh(t))**2*(t[1]-t[0]); e=0; keep=near>1e-150
for s in (-1.5,-.5,-.1,.4,.9):
    for n in (0,1,4): e=max(e,abs(np.sum(np.sin(pi*near[keep])**s*np.sin((2*n+1)*pi*near[keep])*wt[keep])/c(s,n)[0]-1))
test('formula for c_s(n) against quadrature',e<1e-9,'relative error %.0e'%e)
n=np.arange(3000); test('c_s(n) > 0 for -2 < s < 1',all((c(s,n)>0).all() for s in np.linspace(-1.93,.97,30) if abs(s+1)>.02))
control('c_s(n) > 0 for s = 1.5',(c(1.5,n)>0).all())
b4=1/(4*pi); test('(h)_n (h^3)_n = 1/J^2',np.max(np.abs(b4*pi**2*c(-.5,n)*c(-1.5,n)-1))<1e-9)
# 3. the matrix M = 4 int sin(pi x)^a sin((2n+1) pi x) sin((2m+1) pi x) dx
def phat(a,K):                                        # int_0^1 sin(pi x)^a cos(2 pi k x) dx by the recursion p(k+1)/p(k) = (k-a/2)/(k+1+a/2)
    r=np.empty(K); r[0]=2**-a*gamma(a+1)/gamma(a/2+1)**2
    for k in range(K-1): r[k+1]=r[k]*(k-a/2)/(k+1+a/2)
    return r
def Mat(a,N,ph=None):
    ph=phat(a,2*N+2) if ph is None else ph; i=np.arange(N); return 2*(ph[np.abs(i[:,None]-i[None,:])]-ph[i[:,None]+i[None,:]+1])
x=(np.arange(200000)+.5)/200000; e=0; M=Mat(1.4,60)
for i,j in ((0,0),(0,3),(5,5),(5,7),(20,31)): e=max(e,abs(4*np.mean(np.sin(pi*x)**1.4*np.sin((2*i+1)*pi*x)*np.sin((2*j+1)*pi*x))-M[i,j]))
test('formula for M against quadrature',e<1e-7,'error %.0e'%e)
off=~np.eye(1500,dtype=bool); test('M_nm < 0 off the diagonal, a = 1.1, 1.4',all((Mat(a,1500)[off]<0).all() for a in (1.1,1.4)))
control('M_nm < 0 off the diagonal, a = 3',(Mat(3.,1500)[off]<0).all())
Psi=lambda R:R-1-np.log(R); psi=lambda R:1-1/R
def H(N): return pi**.5*c(-.5,np.arange(N)),pi**1.5*c(-1.5,np.arange(N))        # factors b dropped
# 4. row and column sums
a=1.4; N=6000; h,h3=H(N); ph=phat(a,2*N+2); e=0
for i in (0,2,9):
    k=np.arange(N); row=2*(ph[np.abs(i-k)]-ph[i+k+1]); r=2*pi**1.5*c(a-1.5,i)[0]; s=np.sum(row*h3); q=2*pi**.5*c(a-.5,i)[0]; sq=np.sum(row*h); e=max(e,abs(s/r-1),abs(sq/q-1))
test('row and column sums are 2 (h)_n c, positive',e<3e-3,'relative error %.0e with 6000 terms (tail of order N^(1/2-a))'%e)
# 5. the truncated inequality
def gapmin(a,trials,N=60):
    M=Mat(a,N); h,h3=H(N); W=M*h[:,None]*h3[None,:]; w=1e9
    for t in range(trials):
        R=np.exp(rng.normal(size=N)*rng.choice([.01,.3,1,3])) if t%2 else np.exp(np.cumsum(rng.normal(size=N))*.3)
        X=psi(R)@W@(R-1); lo=W.sum(1)@Psi(1/R)+W.sum(0)@Psi(R); w=min(w,(X-lo)/(abs(X)+abs(lo)))
    return w
g=gapmin(1.4,20000); test('truncated inequality, 20000 ratios',g>=-1e-12,'smallest relative gap %.1e'%g)
g=gapmin(3.,3000); control('truncated inequality for a = 3',g>=-1e-12,'gap %.1e'%g)
# 6. the edge term goes to zero like N^(1-a) for ratios R_n that vary slowly
def edge(a,N,R):
    L=12*N; h,h3=H(L); ph=phat(a,L+N+2); m=np.arange(N+1,L); s=0.
    for i in range(N+1):
        w=np.abs(2*(ph[m-i]-ph[m+i+1])); s+=np.sum(w*(h[i]*h3[m]*(psi(R[i])*(R[m]-1)-Psi(1/R[i]))-h[m]*h3[i]*Psi(R[i])))
    return s
res=[]
for N in (100,200,400,800,1600):
    R=np.exp(.5*np.sin(2*np.log(np.arange(12*N)+1.))); res.append(edge(a,N,R)*N**(a-1))
test('edge term times N^(a-1) bounded',max(map(abs,res))<4*min(map(abs,res))+3,' '.join('%.3f'%v for v in res))
rough=[edge(a,N,np.exp(.5*rng.choice([-1,1],size=12*N))) for N in (100,400,1600)]
control('edge term small for rough R_n',abs(rough[-1])<.1,' '.join('%.3f'%v for v in rough))
# 7. Lemma on the tower
al=np.exp(rng.uniform(-4,4,10**6)); aa=np.exp(rng.uniform(-4,4,10**6)); q=(aa-1)*(aa*al-1)-(1-1/al)*(aa*aa-al); low=.75*(al-1)**2/(al-1+1/al)
test('q >= (3/4)(alpha-1)^2/(alpha-1+1/alpha)',np.min((q-low)/(1+np.abs(q)))>-1e-12)
control('the same with 3/4 replaced by 1',np.min(q-low*4/3)>-1e-12)
# 8. the identity behind the uniqueness proof, and its contraction
e=0; rat=0
for t in range(200):
    L=8; A=rng.normal(size=(L,L)); A=A-A.T; s=np.diag(rng.uniform(.01,3,L)); w=rng.uniform(.1,3); q=np.linalg.inv(w*np.eye(L)+s-A); e=max(e,np.max(np.abs((q+q.T)/2-q.T@(w*np.eye(L)+s)@q)),np.max(np.abs((q+q.T)/2-q@(w*np.eye(L)+s)@q.T)))
    rat=max(rat,np.max(np.diag(q.T@s@q)/np.diag(q)))
test('q + q^T = 2 q^T (w+s) q',e<1e-9 and rat<1,'error %.0e, largest quotient %.3f < 1'%(e,rat))
# 9. the simpler bath: phi(0) and I
a=np.linspace(-7,7,281); da=a[1]-a[0]; A2=a[:,None]**2; B2=a[None,:]**2; ww=1/(np.cosh(A2/2)*np.cosh(B2/2)); xs=np.linspace(-40,40,801)
ph=np.array([.25*np.sum(ww*np.cosh(x/2)/np.cosh((x+A2-B2)/2))*da*da for x in xs]); Ich=np.sum(1/(4*np.cosh(xs/2)**2)/(2*ph))*(xs[1]-xs[0])
test('simpler bath: phi(0) and I',abs(ph[400]-2.14706726)<1e-6 and abs(Ich-.20883194)<1e-6,'%.8f %.8f'%(ph[400],Ich))
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
print('RESULT ok' if not bad else 'RESULT FAILED %d'%bad)
