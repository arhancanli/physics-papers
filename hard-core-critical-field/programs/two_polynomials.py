# Program two for Theorem 2.2, written separately: ball arithmetic. z = u^2; (u/2)coth(u/2T) is concave in z, so a tangent is an upper bound: two linear conditions per cell of x, cells by bisection.  usage: python3 two_polynomials.py [control: T = 1.62, must be refused]
import json, sys, os, resource, math
from fractions import Fraction as Fr
from flint import arb, arb_poly, ctx
ctx.prec=100
P=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'polynomials.json'))); CONTROL='control' in sys.argv[1:]; p=[Fr(a) for a in P['p']]; q=[Fr(a) for a in P['q']]; be=Fr(P['b'])
A=lambda f: arb(f.numerator)/arb(f.denominator)
W=[1]; u0,u1=1,3; cb=1; mom=[Fr(1)]
for n in range(1,12):
    cb=cb*(2*n)*(2*n-1)//(n*n); mom.append(Fr(cb*u1,36**n)); u0,u1=u1,((10*n*n+10*n+3)*u1-9*n*n*u0)//((n+1)**2)
m=lambda i: mom[i//2] if i%2==0 else Fr(0)
qq=[Fr(0)]*(2*len(q)-1)
for i,a in enumerate(q): qq[2*i]=a
print('deg p',len(p)-1,'deg q',len(qq)-1,' <q>-beta/2 =',sum(a*m(2*i) for i,a in enumerate(q))-be/2)
pi=arb.pi(); G0=arb(6).sqrt()/(32*pi**3)*(arb(1)/24).gamma()*(arb(5)/24).gamma()*(arb(7)/24).gamma()*(arb(11)/24).gamma()
# x^i/(1-x) = 1/(1-x) - (1+..+x^(i-1))
rat=sum((-a*sum(m(k) for k in range(i)) for i,a in enumerate(p)),Fr(0)); v=arb(1)/2-3*A(be)-(A(sum(p))*G0+A(rat))/6
print('v_* =',v.str(8))
bad_=0
if not CONTROL: ok=bool(v>=arb('0.001563')) and sum(a*m(2*i) for i,a in enumerate(q))==be/2; bad_+=not ok; print(('CERTIFIED ' if ok else 'REFUSED   ')+'v_* >= 0.001563, mean of q = b/2')
T=arb('1.62') if CONTROL else arb('1.58'); pp=arb_poly([A(a) for a in p]); pq=arb_poly([A(a) for a in qq]); dp=pp.derivative(); dq=pq.derivative(); Tf=float(T.mid())
def g(z): u=z.sqrt(); return u/2/((u/(2*T)).tanh())
def dg(z): u=z.sqrt(); w=u/(2*T); return (1/w.tanh()-w/w.sinh()**2)/(4*u)
gf=lambda z:(lambda u:(1/math.tanh(u/2/Tf)-(u/2/Tf)/math.sinh(min(u/2/Tf,300))**2)/(4*u))(math.sqrt(z))
def cell(a,b):
    x=arb((a+b)/2,(b-a)/2*(1+1e-14)); xm=arb((a+b)/2); h=x-xm
    pv=pp(xm)+dp(x)*h; qval=pq(xm)+dq(x)*h; ka=1-6*A(be)*(1-x)
    if not (pv>0 and qval>0 and ka>0): return False
    # z0 with ka*g'(z0) slightly below lower end of q
    tgt=float((qval/ka).lower()); 
    if tgt<=0: return False
    if tgt>=gf(1e-6): z0=1e-6
    else:
        lo,hi=1e-6,1.
        while gf(hi)>tgt: hi*=4
        for _ in range(60):
            mid=(lo*hi)**.5
            if gf(mid)>tgt: lo=mid
            else: hi=mid
        z0=hi*(1+1e-7)
    z=arb(z0); d=dg(z); return (qval-ka*d>=0) and (pv-ka*(g(z)-d*z)>=0)
st=[(-1.0,1.0)]; n=0; bad=0
while st:
    a,b=st.pop()
    if b-a<.01 and cell(a,b): n+=1; continue
    if b-a<1e-7: bad+=1; break
    c=(a+b)/2; st+=[(a,c),(c,b)]
bad_+=bool(bad); print(('CERTIFIED ' if not bad else 'REFUSED   ')+'(12.6) on [-1,1] for T = %s, cells %d'%(T.str(4),n))
print("RESULT two_polynomials: %d refused, memory %.0f MB"%(bad_,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
sys.exit(1 if bad_ else 0)
