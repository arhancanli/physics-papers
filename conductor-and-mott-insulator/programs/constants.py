# All constants of the paper, each by two methods (floating point; numpy, scipy).
import numpy as np, sys, resource
from math import comb, factorial, pi, sqrt
from fractions import Fraction
from scipy.special import ive
from scipy.integrate import quad
from scipy.optimize import brentq
ok=True
def test(name,c,control=False):
    global ok
    if control: print('CONTROL %s: %s'%(name,'refused' if not c else 'ACCEPTED')); ok&=not c
    else: print('%s: %s'%(name,'ok' if c else 'FAIL')); ok&=bool(c)
# 1. I_d = mean of eps(p)^(-1/2), eps(p) = sum (2 - 2 cos p): heat kernel, and midpoint sums with a two-term extrapolation in the mesh
I={}
for d,ref in ((2,.642882),(3,.455344)):
    f=lambda s: 2*ive(0,2*s*s)**d; a=(quad(f,0,50,limit=400)[0]+quad(lambda s:2*(4*pi*s*s)**(-d/2)*(1+d/(16*s*s)),50,np.inf)[0])/sqrt(pi); v=[]
    for n in (48,96,192):
        e=2-2*np.cos(2*pi*(np.arange(n)+.5)/n)
        if d==2: v.append(((e[:,None]+e[None,:])**-.5).mean())
        else: e2=(e[:,None]+e[None,:]).ravel(); v.append(np.mean([((e2+x)**-.5).mean() for x in e]))
    p=d-1; r=[(2**p*v[i+1]-v[i])/(2**p-1) for i in (0,1)]; b=(2**(p+2)*r[1]-r[0])/(2**(p+2)-1); I[d]=a; print('I_%d = %.6f (heat kernel), %.6f (midpoint sums); I_d^-2 = %.4f'%(d,a,b,a**-2)); test('I_%d'%d,abs(a-b)<2e-5 and abs(a-ref)<2e-6)
test('I_3 divided by sqrt 2',abs(I[3]/sqrt(2)-.455344)<1e-3,True)
# 2. insulating thresholds u/t = 8 S_max/t. (O): d orbitals, two neighbours each; (C): 2d neighbours. Closed form, and maximisation over one-body matrices
def Smax(neigh,orb,trials=300,seed=1):       # star of one site: P on 1+neigh points for each orbital; maximise 2 sum |P_0y|
    rng=np.random.default_rng(seed); best=0.; n=1+neigh; val=lambda V:2*abs((V@V.T)[0,1:]).sum()
    for _ in range(trials):
        k=rng.integers(1,n+1); V=np.linalg.qr(rng.normal(size=(n,k)))[0]; s=.3; b=val(V)
        for _ in range(150):
            W=np.linalg.qr(V+s*rng.normal(size=V.shape))[0]; w=val(W)
            if w>b: V,b=W,w
            else: s*=.95
        best=max(best,b)
    return orb*best
for name,neigh,orb in (('O d=2',2,2),('O d=3',2,3),('C d=2',4,1),('C d=3',6,1)):
    a=8*orb*sqrt(neigh); b=8*Smax(neigh,orb); print('threshold %s: u/t = %.4f (closed form, density 1/2), %.4f (search)'%(name,a,b)); test('threshold '+name,b<=a+1e-9 and b>.99*a)
print('  at density nu the threshold is multiplied by 2 sqrt(nu(1-nu)): nu=.1 -> %.4f, nu=.25 -> %.4f'%(2*sqrt(.09),2*sqrt(.1875))); test('threshold 12 t for O, d = 3 (coupling without flux)',8*Smax(2,3)<=12,True)
# 3. condition (Z): closed walks W_n and sum of B^2; Taylor coefficients a_n of log(1+e^(mu/T+y)) by a contour integral and by exact integer polynomials in f
NM=60; W={}; S={}
for n in range(2,NM+1,2):
    h=n//2; W[n]=0; S[n]=Fraction(0)
    for a in range(h+1):
        for b in range(h-a+1): c=h-a-b; k=factorial(n)//(factorial(a)*factorial(b)*factorial(c))**2; W[n]+=k; S[n]+=k*Fraction(a*b+a*c+b*c)**2
test('closed walks 6, 90, 1860, 44730',[W[n] for n in (2,4,6,8)]==[6,90,1860,44730]); test('sum of B^2 over walks of length 4 is 72; length 6 recounted',S[4]==72 and S[6]==sum(Fraction(factorial(6),(factorial(a)*factorial(b)*factorial(3-a-b))**2)*(a*b+(a+b)*(3-a-b))**2 for a in range(4) for b in range(4-a)))
P=[0,1]; EU={1:P}
for n in range(2,NM+1):
    D=[0]*(len(P)+1)
    for i,a in enumerate(P):
        if i: D[i]+=i*a; D[i+1]-=i*a
    P=D; EU[n]=P
def aE(y): f=Fraction(1/(1+np.exp(-y))).limit_denominator(10**12); return {n:float(sum(a*f**i for i,a in enumerate(p)))/factorial(n) for n,p in EU.items()}
def aC(y): R=.9*abs(1j*pi+y); M=4096; z=R*np.exp(2j*pi*np.arange(M)/M); c=np.fft.fft(1/(1+np.exp(-(y+z))))/M; return {n:(c[n-1]/R**(n-1)).real/n for n in range(1,NM+1)}
k=2*np.cos(2*pi*(np.arange(48)+.5)/48); K=(k[:,None,None]+k[None,:,None]+k[None,None,:]).ravel()
def Z(nu,T,A):
    mu=brentq(lambda m:(1/(1+np.exp(np.clip((-K-m)/T,-500,500)))).mean()-nu,-60*T-10,60*T+10); a=A(mu/T); rad=6/T/abs(1j*pi+mu/T); return 8*a[4],sum(max(-a[n],0)*T**(4-n)*float(S[n]) for n in range(6,NM+1,2))/3,rad
res=[]
for nu,T,want in ((.05,2.70,True),(.1,4.65,True),(.125,5.75,True),(.2,20.,True),(.05,2.6,False),(.1,4.5,False),(.125,5.5,False),(.22,1000.,False)):
    x=Z(nu,T,aC); y=Z(nu,T,aE); z=[l>r and q<1 for l,r,q in (x,y)]; res.append(z==[want,want] and abs(x[0]/y[0]-1)<1e-6 and abs(x[1]/y[1]-1)<1e-3); print('nu=%.3f T=%.2f: 8a_4 = %.5e, right side %.5e | %.5e, %.5e | radius ratio %.2f -> (Z) %s'%(nu,T,x[0],x[1],y[0],y[1],x[2],z[0]))
test('condition (Z), both methods',all(res)); g=lambda f:f*(1-f)*(1-6*f+6*f*f)/24
test('a_4 changes sign at (3-sqrt 3)/6 = %.4f'%((3-sqrt(3))/6),g(.2113)>0>g(.2114) and abs(aC(np.log(.2/.8))[4]-g(.2))<1e-12); test('a_4 positive at density 1/4',g(.25)>0,True)
# 4. constants of the cubic band (Lemma on electrons, case (C)), hopping tau = t: c_Z, C_P, xi = min(1, c_Z/(16 C_P)), p = bond value; walks up to length NM
for nu,T in ((.05,3.),(.05,5.),(.1,5.),(.1,8.),(.125,8.),(.2,20.)):
    out=[]
    for A in (aC,aE):
        mu=brentq(lambda m:(1/(1+np.exp(np.clip((-K-m)/T,-500,500)))).mean()-nu,-60*T-10,60*T+10); a=A(mu/T); v=1/T
        cZ=8*a[4]*v**4-sum(max(-a[n],0)*v**n*float(S[n]) for n in range(6,NM+1,2))/3; CP=sum(n*abs(a[n])*v**(n-1)*W[n]/6 for n in range(4,NM+1,2))*sum(n*abs(a[n])*v**(n-1)*float(S[n]) for n in range(4,NM+1,2))/3
        p=(K/6/(1+np.exp((-K-mu)/T))).mean(); out.append((cZ,CP,min(1,cZ/(16*CP)),p))
    print('CZ nu=%.3f T=%5.1f: c_Z %.3e C_P %.3e xi %.4f p %.4f | second method %.3e %.3e %.4f'%((nu,T)+out[0]+out[1][:3])); test('constants at nu=%.3f T=%.0f'%(nu,T),out[0][0]>0 and abs(out[0][2]/out[1][2]-1)<1e-4)
# 5. trial states cos^(2n)(theta/2): <cos> = 1 - 1/(2n+1), <q^2> = n^2/(4n-1) <= n/3
th=2*pi*np.arange(4096)/4096; t=[]
for n in (1,2,5,20): p=np.cos(th/2)**(4*n); p/=p.sum(); q=n*n*(np.cos(th/2)**(4*n-2)*np.sin(th/2)**2).sum()/(np.cos(th/2)**(4*n)).sum(); t.append(abs((p*np.cos(th)).sum()-1+1/(2*n+1))<1e-12 and abs(q-n*n/(4*n-1))<1e-10 and q<=n/3+1e-12)
test('trial states',all(t)); print('peak %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10))); print('RESULT ok' if ok else 'RESULT FAILED')
