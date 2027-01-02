# Second program for the constants of Theorem 1, written from the statement. Decimal arithmetic, 50 digits, EVERY operation rounded in the safe direction.
# For a density interval it bounds: norm of B Psi from below, cost of one dressed pair from above, theta = (cost up + cost down)/gap. Limit L -> infinity.
# Differences to constants.py: (a) decimal intervals, not fractions; (b) own cell grid in N/V; (c) 'signed' version: the hop cost of adding and of removing a pair
# have opposite signs of S^z, so only ONE of them counts in full, the other only through the fluctuation of S^z.
import sys
from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING, localcontext
getcontext().prec=50
def op(r,f):
    with localcontext() as c: c.rounding=r; return f()
up=lambda f: op(ROUND_CEILING,f); dn=lambda f: op(ROUND_FLOOR,f)
class I:
    def __init__(s,a,b=None): s.a=D(a); s.b=D(a if b is None else b); assert s.a<=s.b
    def __add__(s,o): o=iv(o); return I(dn(lambda:s.a+o.a),up(lambda:s.b+o.b))
    def __sub__(s,o): o=iv(o); return I(dn(lambda:s.a-o.b),up(lambda:s.b-o.a))
    def __mul__(s,o):
        o=iv(o); p=[(x,y) for x in (s.a,s.b) for y in (o.a,o.b)]
        return I(min(dn(lambda:x*y) for x,y in p),max(up(lambda:x*y) for x,y in p))
    def __truediv__(s,o): o=iv(o); assert o.a>0; return s*I(dn(lambda:1/o.b),up(lambda:1/o.a))
    def sqrt(s): return I(max(D(0),s.a.sqrt().next_minus()),s.b.sqrt().next_plus())
    __radd__=__add__; __rmul__=__mul__
def iv(x): return x if isinstance(x,I) else I(x)
def hull(x,y): return I(min(x.a,y.a),max(x.b,y.b))
def run(M=10000,g2=None,t=I('1.97802e-5','1.97803e-5'),gap=D(17),F2=I('0.67765'),lo=D('.35'),hi=D('.65'),cells=1500):
    g2=g2 or I(25)/9; sm=I(M+1)/2; T=2*t*sm*sm; beta=sm*sm/(I(M)*M)
    sN=(T*6/(2*gap)).sqrt(); sY=(T*F2/(2*gap)).sqrt()
    out=dict(theta=D(0),signed=D(0),m2=D(9),m2s=D(9),sN=sN.b,sY=sY.b,T=T.b,beta=beta.b,cost=D(0))
    for i in range(cells):
        d0=lo+(hi-lo)*i/cells; d1=lo+(hi-lo)*(i+1)/cells; rho=I(1-d1,1-d0)                       # filling N/(MV)
        f=lambda r: I(r)*(1-D(r)); qlo=min(f(rho.a).a,f(rho.b).a); qhi=D('.25') if rho.a<=D('.5')<=rho.b else max(f(rho.a).b,f(rho.b).b)
        # q(k)=(k+1)(M-k)/M^2 lies in [rho(1-rho), rho(1-rho)+1/M], |q(k)-q(k')|<=|k-k'|/M, 0<=q<=beta; second raise: shift of k by one
        fl=2*beta*sN/M; u2=I(qlo)*qlo-I(0,fl.b); u2lo=u2.a; top=I(qhi)+I(2)/M; U2=(top*top+fl).b
        m=max(abs(rho.a-D('.5')),abs(rho.b-D('.5')))*M
        def hop(a):                                                                            # 12 terms 2t |(a+|dN|) q q'| |q q'| / |u|^2
            z=(I(a)*a*U2+beta*beta*(2*I(a)*sN+sN*sN)).sqrt(); return (24*t*z*I(U2).sqrt()/u2lo).b
        full=hop(m+2); part=hop(D(2)); coul=(g2*F2/2).b; cross=(g2*fl*sY/u2lo).b
        cost=up(lambda:full+coul+cross); th=up(lambda:2*cost/gap); ts=up(lambda:(2*coul+2*cross+full+part)/gap)
        m2=dn(lambda:(1-th)*u2lo); m2s=dn(lambda:(1-ts)*u2lo); o2=dn(lambda:(1-2*th)*u2lo); o2s=dn(lambda:(1-2*ts)*u2lo)
        if th>out['theta']: out.update(theta=th,parts=(coul,full,part,cross),at=d0)
        out['signed']=max(out['signed'],ts); out['m2']=min(out['m2'],m2); out['m2s']=min(out['m2s'],m2s); out['cost']=max(out['cost'],cost)
        out['ord']=min(out.get('ord',D(9)),o2); out['ords']=min(out.get('ords',D(9)),o2s)
    return out
def fl5(x): return x.quantize(D('.00001'),rounding=ROUND_FLOOR)
def show(n,o):
    b2=up(lambda:o['beta']*o['beta'])
    print(f"{n}: T<={o['T']:.3f} std N<={o['sN']:.3f} std y<={o['sY']:.3f} worst at delta={o['at']:.4f}: field {o['parts'][0]:.4f} hops {o['parts'][1]:.4f} (fluctuation {o['parts'][2]:.4f}) cross {o['parts'][3]:.4f}")
    print(f"   theta<={o['theta']:.4f}  (signed: {o['signed']:.4f}) | matrix element^2>={fl5(o['m2'])} (signed {fl5(o['m2s'])}) | order>={fl5(o['ord'])} (signed {fl5(o['ords'])}) | |W|/w<={up(lambda:b2/o['m2']):.4f} (signed {up(lambda:b2/o['m2s']):.4f})")
if __name__=='__main__':
    a=run(); show('theorem',a); ok=a['theta']<=D('.2167') and a['m2']>=D('.04') and a['ord']>=D('.028') and up(lambda:a['beta']**2/a['m2'])<=D('1.57')
    print('CHECK theta<=.2167, element^2>=.040, order>=.028, |W|/w<=1.57:',ok)
    c=[('charge squared x 12',run(g2=I(25)/9*12,cells=150)),('gap .77 in place of 17',run(gap=D('.77'),cells=150)),('hopping x 9',run(t=9*I('1.97802e-5','1.97803e-5'),cells=150))]
    for n,o in c: print('CONTROL (must give theta>1):',n,f"{o['theta']:.2f} signed {o['signed']:.2f}",'refused' if o['theta']>1 else 'BAD')
    good=ok and all(o['theta']>1 for n,o in c); print('ALL AS EXPECTED' if good else 'FAILED'); sys.exit(0 if good else 1)
