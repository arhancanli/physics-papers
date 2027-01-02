# Constants and tables of the paper, from the formulas of the text alone. Exact rational arithmetic where the text says "exact".
from fractions import Fraction as Q
import math
fl=lambda x:math.floor(10*x)/10   # guaranteed times are rounded down
bad=0
def chk(n,c,show=''):
    global bad; bad+=not c; print(('ok   ' if c else 'FAIL ')+n,show)
# closed forms: int_0^1 y^2(1-y)^2 e^{4y} dy and int_0^1 [1-(1+2y)(1-y)^2](1-y)^2 e^{4y} dy through moments of e^{4y}: value = A e^4 + B with A,B rational
def mom(p):   # p = list of coefficients; returns A,B with int_0^1 p e^{4y} = A e^4 + B
    A=B=Q(0)
    for k,c in enumerate(p):
        # int y^k e^{4y} = e^4 sum_j (-1)^j k!/(k-j)!/4^{j+1} - (-1)^k k!/4^{k+1}
        A+=c*sum(Q((-1)**j*math.factorial(k),math.factorial(k-j)*4**(j+1)) for j in range(k+1)); B-=c*Q((-1)**k*math.factorial(k),4**(k+1))
    return A,B
def mul(a,b):
    r=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
o=[Q(1),Q(-1)]; o2=mul(o,o); y2=[Q(0),Q(0),Q(1)]
h=[-x for x in mul([Q(1),Q(2)],o2)]; h[0]+=1
e4=math.exp(4); I1=(lambda a:float(a[0])*e4+float(a[1]))(mom(mul(y2,o2))); I2=(lambda a:float(a[0])*e4+float(a[1]))(mom(mul(h,o2)))
simp=lambda f,n=2000:sum((1 if i in(0,n) else 4 if i%2 else 2)*f(i/n) for i in range(n+1))/(3*n)
chk('I1',abs(I1-simp(lambda y:y*y*(1-y)**2*math.exp(4*y)))<1e-9 and I1<.325,f'{I1:.6f}'); chk('I2',abs(I2-simp(lambda y:(1-(1+2*y)*(1-y)**2)*(1-y)**2*math.exp(4*y)))<1e-9 and I2<.5625,f'{I2:.6f}')
beta=(I1/2+I2)*2*math.exp(-1.5); chk('beta <= 0.324',beta<.324,f'{beta:.5f}')
# (1+z+z^2)^2/(z^4(1+2z)) <= A + 2 g^2 on (0,1]: p(z)=(1+2z)[A z^4+2(1-3z^2+2z^3)^2]-(1+z+z^2)^2 > 0; exact: interval subdivision with rational Taylor remainder
def poly(A):
    a=[Q(1),Q(0),Q(-3),Q(2)]; b=[2*x for x in mul(a,a)]; b[4]+=A; p=mul([Q(1),Q(2)],b); s=mul([Q(1)]*3,[Q(1)]*3)
    for i,x in enumerate(s): p[i]-=x
    return p
def positive(p,lo=Q(0),hi=Q(1),depth=0):
    # p(m+h) expanded; positive if the centre value beats the sum of the rest
    m=(lo+hi)/2; r=(hi-lo)/2; c=list(p); n=len(c)
    for i in range(n):
        for j in range(n-2,i-1,-1): c[j]+=m*c[j+1]
    if c[0]>sum(abs(x)*r**k for k,x in enumerate(c) if k): return True
    if c[0]<=0 or depth>40: return False
    return positive(p,lo,m,depth+1) and positive(p,m,hi,depth+1)
chk('21 + 2g^2 (exact)',positive(poly(Q(21)))); chk('CONTROL 19 + 2g^2 must fail',not positive(poly(Q(19))))
# y=sqrt(Y/P): 0.75 y^2 - beta y - 21/8 <= 0
y=(beta+math.sqrt(beta**2+4*.75*21/8))/1.5; chk('<g^2> <= 4.41 P',y*y<4.41,f'{y*y:.4f}'); chk('sqrt(2*4.41) < 3',math.sqrt(8.82)<3)
mx=max((2/z**3-2-((1-z)**2*(1+2*z)/z**2)**2,z) for z in [i/20000 for i in range(200,20001)]); chk("g' <= 13 + g^2",mx[0]<13,f'{mx[0]:.3f} at z={mx[1]:.3f}')
def poly2(A):   # z^4 (A + g^2 - g') as a polynomial in z = 1-y
    a=[Q(1),Q(0),Q(-3),Q(2)]; s=mul(a,a); s[4]+=A+2; s[1]-=2; return s
chk("g' <= 13 + g^2 (exact)",positive(poly2(Q(13)))); chk("CONTROL 12 + g^2 must fail",not positive(poly2(Q(12))))
for d,c in ((1,3.51),(2,6.42),(3,17.4)):
    v=1+sum(math.exp(1-j)*j**d for j in range(1,200)); chk(f'C_{d}',v<c,f'{v:.3f}')
gold=lambda f,a,b:max((f(a+(b-a)*i/4000),a+(b-a)*i/4000) for i in range(1,4000))
def c(q,s): return gold(lambda z:(math.pi/2-q-z)**2*math.sqrt(math.sin(z)),0,(math.pi/2-q)/2)[0]*s
print('c(q), G and J, q=0,0.3,0.6,1.0,1.3:',[(f'{c(q,math.pi/8):.4f}',f'{c(q,.5):.4f}') for q in (0,.3,.6,1.,1.3)])
def S(q):   # 2 int sqrt(2V/U), V=cos q-cos(q+x)-x sin q, per sqrt(J/U)
    V=lambda x:math.cos(q)-math.cos(q+x)-x*math.sin(q)
    if q==0: return 16.0
    lo,hi=math.pi-2*q,2*math.pi
    for _ in range(80):
        m=(lo+hi)/2; lo,hi=(m,hi) if V(m)>0 else (lo,m)
    return 2*simp(lambda w:math.sqrt(max(0,2*V(lo*(1-w*w))))*2*w*lo,4000)
print('semiclassical exponent q=0.3, 1.0:',f'{S(.3):.3f} {S(1.):.3f}','ratio at 0.3:',f'{S(.3)/c(.3,.5):.1f}')
wp=2*math.pi*20e9
def tab(case,q,r,D=1000,d=3):    # r=E_J/E_C, J/U=r/8
    JU=r/8; J=wp*math.sqrt(JU); U=wp/math.sqrt(JU); best=None
    for i in range(1,4000):
        de=(math.pi/2-q)/4*i/4000; s2=(.5 if case=='J' else 2/math.pi)*math.sqrt(1/(JU*math.sin(2*de)))
        if math.pi/2-4*de-q<math.sqrt(3*s2): continue
        u=U*(1 if case=='J' else 4); K=max(J*de**3/6,4*u/de**2); X=(math.pi/2-2*de-q)**2/(4*s2); l10=math.log(10)
        if case=='J': v=(math.log(.01/(3*K*D))+X)/l10
        else:
            lo,hi=-40.,400.
            for _ in range(70):
                m=(lo+hi)/2; t=10**m; f=math.log(24*d*17.4*K)+m*l10+d*math.log(4*math.e*(4*d-1)*J*t+3)-X-math.log(.01); lo,hi=(m,hi) if f<0 else (lo,m)
            v=lo
        if best is None or v>best[0]: best=(v,de,math.sin(q)-s2/2)
    return best
for q in (.3,1.):
    print(f'Table 1 (case J, 1000 junctions) q={q}:',*[(f'{r:.0e}: '+(f'{fl(b[0])}' if (b:=tab("J",q,r)) else 'none')) for r in (1e4,3e4,1e5,3e5,1e6,1e7)])
    print('   semiclassical estimate:',*[f'{math.floor((S(q)*math.sqrt(r/8)-math.log(1000*wp))/math.log(10))}' for r in (1e4,3e4,1e5,3e5,1e6,1e7)])
    print(f'Table 2 (case G, d=3, every size) q={q}:',*[(f'{r:.0e}: '+(f'{fl(b[0])} (sin>={b[2]:.3f})' if (b:=tab("G",q,r)) else 'none')) for r in (1e5,1e6,3e6,1e7,1e8)])
for a in (10,30): print(f'junction {a} um^2, 1 uA/um^2, 50 fF/um^2: E_J/E_C = {(1.054571817e-34*a*1e-6/(2*1.602176634e-19))/(1.602176634e-19**2/(2*50e-15*a)):.2e}')
# Section "What a laboratory can see": estimate, every one of L junctions slips at the rate wp exp(-B(q)(E_J/8E_C)^(1/2)); current that lives one second, in units of I_0
def lives(r,L,pre=1):
    need=math.log(pre*L*wp)/math.sqrt(r/8); lo,hi=0.,1.57
    if S(1e-6)<need: return 0.
    for _ in range(30): m=(lo+hi)/2; lo,hi=(m,hi) if S(m)>need else (lo,m)
    return math.sin(lo)
for L,w in ((100,(.30,.53,.70,.88)),(10**4,(.24,.48,.66,.86))):
    v=[lives(r,L) for r in (100,300,1000,1e4)]; chk(f'estimate, current that lives 1 s in a ring of {L}, E_J/E_C = 100, 300, 1000, 1e4',all(abs(x-y)<.0051 for x,y in zip(v,w)),' '.join(f'{x:.3f}' for x in v))
v=[lives(100,100,100),lives(1000,100,100)]; chk('the same with a prefactor of 100, ring of 100, E_J/E_C = 100, 1000',abs(v[0]-.24)<.0051 and abs(v[1]-.66)<.0051,' '.join(f'{x:.3f}' for x in v))
print('ALL OK' if not bad else f'{bad} FAILED')
