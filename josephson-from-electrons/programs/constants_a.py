"""Table 1, program A: lower bounds for the number a of Theorem 3.1.
Interval arithmetic: every operation on [lo,hi] is followed by one step outwards (numpy.nextafter); cos gets an absolute margin 1e-15.
Bound for all even L >= 1000, all 0 < g <= g_1, all phases and all v in [v_1,1] at once.
usage: python3 constants_a.py [CASE NUMBERS]      (default: all, about two minutes, 40 MB)"""
import sys, math, resource
import numpy as np
up=lambda x: np.nextafter(x,np.inf); dn=lambda x: np.nextafter(x,-np.inf)
class I:                                        # interval, endpoints are floats or arrays
    __slots__=('lo','hi')
    def __init__(s,lo,hi=None): s.lo=np.asarray(lo,float); s.hi=s.lo if hi is None else np.asarray(hi,float)
    def __add__(s,o): o=iv(o); return I(dn(s.lo+o.lo),up(s.hi+o.hi))
    __radd__=__add__
    def __sub__(s,o): o=iv(o); return I(dn(s.lo-o.hi),up(s.hi-o.lo))
    def __rsub__(s,o): return iv(o)-s
    def __mul__(s,o):
        o=iv(o); p=[s.lo*o.lo,s.lo*o.hi,s.hi*o.lo,s.hi*o.hi]; return I(dn(np.minimum(np.minimum(p[0],p[1]),np.minimum(p[2],p[3]))),up(np.maximum(np.maximum(p[0],p[1]),np.maximum(p[2],p[3]))))
    __rmul__=__mul__
    def __truediv__(s,o): o=iv(o); assert np.all(o.lo>0); return s*I(dn(1/o.hi),up(1/o.lo))
    def __rtruediv__(s,o): return iv(o)/s
iv=lambda x: x if isinstance(x,I) else I(x)
dec=lambda x: I(dn(float(x)),up(float(x)))      # a decimal fraction that is not a binary number
sqrt=lambda x: I(dn(np.sqrt(np.maximum(x.lo,0))),up(np.sqrt(x.hi)))
pos=lambda x: I(np.maximum(x.lo,0),np.maximum(x.hi,0))
cap=lambda x: I(np.minimum(x.lo,1),np.minimum(x.hi,1))
PI=dec(math.pi); BIG=1+1e-11                    # factor for sums of at most 1e5 nonnegative terms (relative error below 1e-10*1e-1)
lam_max=lambda g: 1+iv(g)-sqrt(1+iv(g)*g)

# --- cells of side h of the square [0,pi]^2, sorted by eps(lower corner); the cell at the origin is treated apart
N=4000; EDGE=np.concatenate([np.geomspace(1e-7,1e-2,1500),np.linspace(1e-2,4,4501)[1:]]); EDGE[-1]=4.
def histogram():
    c=2-2*np.cos(np.arange(N)*(np.pi/N)); cnt=np.zeros(len(EDGE))
    for i in range(N):
        e=c[i]+c-1e-14; e=e[e<=4]; e=e[1:] if i==0 else e
        j=np.searchsorted(EDGE,e,side='right')-1; assert j.min()>=0
        cnt+=np.bincount(np.minimum(j,len(EDGE)-2),minlength=len(EDGE))
    return cnt[:-1]
CNT=histogram(); LEFT,RIGHT=I(EDGE[:-1]),I(EDGE[1:])
# --- mesh on the axis and ranges of L
LL=np.geomspace(1000,15000,31); LL[0]=1000.
Q=np.unique(np.concatenate([np.geomspace(2*np.pi/15000,.1,800),np.linspace(.1,np.pi,3000),2*np.pi/LL])); JQ=np.clip(np.searchsorted(EDGE,(2-2*np.cos(Q))-1e-14,side='right')-1,0,len(EDGE)-2)
IQ=np.array([np.argmin(np.abs(Q-2*np.pi/l)) for l in LL])

def bracket(g0,g1,l0,l1,beta,v1):
    b=dec(beta); G0,G1,L0,L1=I(g0),I(g1),I(l0),I(l1); dl=2*(1-dec(v1))           # dl = delta(v_1)
    o2=1-b*L1; o=sqrt(o2); K=o*(1+o)*(1+o)/4                                       # smallest o and K of the cell, for all delta
    # lam' = 1+g-|1-g e^{i theta}| = 1+g-((1-g)^2+2 lam(1+g)-lam^2)^(1/2) increases with g and decreases with lam (for lam < 1-g); also lam' >= lam
    lp=1+G0-sqrt((1-G0)*(1-G0)+2*L1*(1+G0)-L1*L1); lp=I(np.maximum(lp.lo,l0)); mx=I(np.maximum(lp.lo,l1)); h1=2*(1+G0)-L1
    def F(l,sh):                                                                    # a(l)(1+rho)^2 at l; y <= l1(1-beta l)/(K sh)
        t=pos(1-b*l); y=cap(L1*t/(K*sh)); r=2/(1+sqrt(1-y)); return t*t/l*r*r
    A1=lambda e: F(e+L0,e+L1); A2=lambda e: F(e+lp,e+mx); B1=lambda e: F(e+h1,e+h1); B2=lambda e: F(e+2,e+2)
    c2=1-G1*G1; tr=iv(0.)
    for A,B in ((A1,B1),(A2,B2)):                                                   # decreasing terms at the left end of a bin, increasing ones at the right end
        P=(A(LEFT)+B(8-RIGHT))/2; M=(B(LEFT)+A(8-RIGHT))/2; P=I(P.hi); M=I(M.hi)
        tr=tr+sqrt(P+M+2*sqrt(P*M+(1-c2)*(P-M)*(P-M)/4))                            # tr sqrt(R)=sqrt(tr R+2 sqrt det R)
    env=np.maximum.accumulate(tr.hi[::-1])[::-1]                                    # decreasing majorant
    h=PI/N; cc=sqrt(c2); mix=sqrt((1+cc)/2)+sqrt((1-cc)/2); c1=2*mix*sqrt(I(2.))
    S=I(float(np.dot(CNT,env))*BIG)*h*h+c1*(PI/2)*2*h*dec(math.log(1+math.sqrt(2)))+3*h*h
    bulk=S*4/(4*PI*PI)*2
    ph=env[JQ]; cum=np.concatenate([[0.],np.cumsum((ph[:-1]*np.diff(Q))[::-1])])[::-1]
    ax=float(np.max(4/LL[:-1]**2*ph[IQ[1:]]+4/(2*np.pi*LL[:-1])*cum[IQ[1:]]))*BIG
    L=LL[-1]; C1=float(c1.hi); ax=max(ax,((4/L**2)*(C1/(2*math.sin(math.pi/L))+3)+(4/(2*math.pi*L))*(C1*math.log(1/math.tan(math.pi/(2*L)))+3*math.pi))*BIG)
    Y=(bulk+2*I(ax))/4; f=(1+dl/2)/(2*b*o2*(1+o)*(1+o))
    r=dec(.5)-(1-o)*(1-o)/(4*o)-(5+G1)/2*b-2*b*G1*(dec(.25)+2*dl/(4-dl*dl))-f*Y*Y
    return float(r.lo),float((2*f*Y).hi),float(f.hi)

X=(0,.02,.06,.12,.2,.3,.42,.55,.68,.8,.9,1.)
def cells(gmax):
    yield 0.,1e-6,0.,float(lam_max(1e-6).hi); g=1e-6
    while g<gmax:
        n=min(g*1.07,gmax); a,b=float(lam_max(g).lo),float(lam_max(n).hi)
        for i in range(len(X)-1): yield g,n,X[i]*a*(1-1e-14),(X[i+1]*b if i<len(X)-2 else b)
        g=n
CASES=[(1.,.1,.12,.067),(.9,.1,.12,.054),(.8,.1,.13,.040),(.7,.1,.13,.026),(.6,.1,.14,.011),(.7,.01,.13,.029),(.6,.01,.13,.018),(.5,.01,.14,.008)]
def refine(c,b,v,a,depth=0):
    """worst values over a covering of the cell c=(g0,g1,l0,l1): a cell that misses the target is cut into four, at most five times"""
    r=bracket(*c,b,v)
    if r[0]>=a or depth==5: return r+(1,)
    g0,g1,l0,l1=c; gm,lm=(g0+g1)/2,(l0+l1)/2
    q=[refine(d,b,v,a,depth+1) for d in ((g0,gm,l0,lm),(g0,gm,lm,l1),(gm,g1,l0,lm),(gm,g1,lm,l1))]
    return min(x[0] for x in q),max(x[1] for x in q),max(x[2] for x in q),sum(x[3] for x in q)
if __name__=='__main__':
    ok=True
    for k in [int(x) for x in sys.argv[1:]] or range(len(CASES)):
        v,g,b,a=CASES[k]; r=[refine(c,b,v,a) for c in cells(g)]; m=min(q[0] for q in r); T=max(q[1] for q in r); f=max(q[2] for q in r)
        good=m>=a and T<=1.02 and f<=1.53; ok&=good
        print('v_1=%.1f g_1=%.2f beta=%.3f: a >= %.5f (Table 1: %.3f), 2fY <= %.3f, f <= %.3f, %d cells %s'%(v,g,b,m,a,T,f,sum(q[3] for q in r),'ok' if good else 'NOT ENOUGH'),flush=True)
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    print('memory %.0f MB'%m); print('CONSTANTS A PASSED' if ok else 'CONSTANTS A FAILED')
