#!/usr/bin/env python3
"""Region program F1: first-order Taylor models (python-flint) for the continued fraction.
b=sqrt(1-a^2)=b0+H1 x1, s=mu/(m Om)=s0+H2 x2, nu=(2w^2-mu^2)/k = n0+G1 H1 x1+G2 H2 x2+rho x3, |x_i|<=1 COMPLEX.
A model (c,l1,l2,l3,e): f = c+l.x+error, |error|<=e.  The bounds e are floats, every operation on them is inflated.
usage: region_f1.py WORKDIR SECONDS   re-certifies every cell of data/region_f1.jsonl (resumes) and then checks cover and links"""
from flint import arb,acb,ctx
import math
ctx.prec=90
Z=acb(0); INF=1+1e-9
def U(z): return float(z.abs_upper())*INF
def D(z): return float(z.abs_lower())/INF
class T:
    __slots__=('c','l','e','L')
    def __init__(s,c,l=(Z,Z,Z),e=0.0):
        s.c=c; s.l=l; s.e=e; s.L=(U(l[0])+U(l[1])+U(l[2]))*INF
    def __add__(s,o):
        if not isinstance(o,T): return T(s.c+o,s.l,s.e)
        a,b=s.l,o.l; return T(s.c+o.c,(a[0]+b[0],a[1]+b[1],a[2]+b[2]),(s.e+o.e)*INF)
    __radd__=__add__
    def __neg__(s): a=s.l; return T(-s.c,(-a[0],-a[1],-a[2]),s.e)
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        a=s.l
        if not isinstance(o,T): return T(s.c*o,(a[0]*o,a[1]*o,a[2]*o),s.e*U(acb(o))*INF)
        b=o.l; c,d=s.c,o.c
        e=((U(c)+s.L)*o.e+(U(d)+o.L)*s.e+s.e*o.e+s.L*o.L)*INF
        return T(c*d,(c*b[0]+d*a[0],c*b[1]+d*a[1],c*b[2]+d*a[2]),e)
    __rmul__=__mul__
    def inv(s):
        i=1/s.c; q=-i*i; a=s.l; X=(s.L+s.e)*INF; m=D(s.c)
        if not m>X: raise ZeroDivisionError('model contains 0')
        return T(i,(q*a[0],q*a[1],q*a[2]),(s.e/m/m+X*X/(m*m*(m-X)))*INF)
    def sqrt(s):
        r=s.c.sqrt(); q=1/(2*r); a=s.l; X=(s.L+s.e)*INF; m=D(s.c); y=X/m*INF
        if not (y<.9 and s.c.real>0): raise ZeroDivisionError('sqrt')
        return T(r,(q*a[0],q*a[1],q*a[2]),(s.e*U(q)+U(r)*y*y/(8*(1-y)))*INF)
    def up(s): return (U(s.c)+s.L+s.e)*INF
    def ball(s): r=arb(0,(s.L+s.e)*INF); return s.c+acb(r,r)
def lam0(c2,m):
    """m(m+1)+lam', power series in cos(theta): lam'=-2 t_1"""
    C=U(c2); assert C<.95; lam=acb(arb(0,C),arb(0,C)); J=14
    for _ in range(40):
        L=U(lam); t=acb(arb(0,C/(2*J*J-L)*INF),arb(0,C/(2*J*J-L)*INF)); assert C/(2*J*J-L)<.5
        for j in range(J-1,0,-1): t=c2/(2*j*(2*j+2*m+1)-lam-(2*j+2)*(2*j+1)*t)
        n=-2*t
        if not U(acb(n.real.rad()))<U(acb(lam.real.rad())): break
        lam=n
    return m*(m+1)+lam
def Lam(c2,m):
    """|Lam-m(m+1)|<=1 on |c2|<=1 : Cauchy bounds for the second-order remainder and the difference quotient"""
    z=c2.c; X=(c2.L+c2.e)*INF; R=.99-U(z); y=X/R; assert R>0 and y<.5
    h=2.0**-20; er=2*h*h/R**3*1.01; d=(lam0(z+h,m)-lam0(z-h,m))/(2*h)+acb(arb(0,er),arb(0,er)); a=c2.l
    return T(lam0(z,m),(d*a[0],d*a[1],d*a[2]),(c2.e*U(d)+2*y*y/(1-y))*INF)
def fraction(b,sv,nu,m,N,last=5):
    """models of D_n = P_n - al_{n-1} rho_n P_{n-1}, n=1..last (P: forward solution times al_0..al_{n-1});
    the zeros nu of each D_n are the modes.  w/(m Om)=sv sqrt(1-kap^2), kap=k/mu"""
    ip=(1+b).inv(); O=((1-b)*ip).sqrt()*acb(.5); mu=(m*sv)*O; kap=2*mu*(nu+(nu*nu+8*(mu*mu)).sqrt()).inv(); k=kap*mu
    cs=(1-kap*kap).sqrt(); w=mu*cs; a=2*(O*(1+b)); a2=1-b*b; I=acb(0,1)
    kb=k*b; ph=(2*m)*(O*((sv*cs-1)*b.inv()-1)); is2=(2*w+ph)*I; V=nu+w*(2*I); u=w+k*I; k2a=k*k*a2
    if not float(is2.c.real.upper())+is2.L+is2.e<1: raise ArithmeticError('al')      # al_j has no zero, j>=0
    c3=2*(b*(u*u))-(2*I)*(u*V)+k2a-(2*I*m)*(k*a)-Lam(-k2a,m)-1+V-2*kb+I*(ph*(1-V))
    b1=2*is2-2+2*nu-4*kb; g1=V; g2=nu+I*ph
    # tail: eps_n=Num/Den, all n>=N (bounds over the whole model)
    B1=b1-4; B0=b1-2+c3; c0=1-is2; A1=2-is2; G1=2-(g1+g2); G0=(1-g1)*(1-g2); e3=(16*kb).ball()
    e2=-2*(B0+c3)+b1*B1-4*(G0+c0+A1*G1); e1=b1*B0+c3*B1-4*(A1*G0+c0*G1); e0=c3*B0-4*(c0*G0)
    r1=(e2.up()/N+e1.up()/N**2+e0.up()/N**3)*INF
    dl=b1.up()/(2*N)+c3.up()/(2*N*N); d2=B1.up()/(2*N)+B0.up()/(2*N*N); dd=(dl+d2+dl*d2)*INF
    if not dd<.5: raise ValueError('N')
    rest=(r1+2*(U(e3)+r1)*dd)*INF; L=float(e3.real.lower())*(1-1e-12)-rest; K=U(acb(0,1)*e3.imag)+rest
    if not (L>0 and K*K*INF<=16*L*N): raise ValueError('N')
    al=lambda n:(n+1)*((n+1)-is2); be=lambda n:(-2*n*n)+n*b1+c3; ga=lambda n:(n-g1)*(n-g2)
    A=-(al(N-1)*ga(N)*(be(N-1)*be(N)).inv()); wN=T(A.c,A.l,(A.e+A.up())*INF); rho=be(N-1)*wN*al(N-1).inv()
    q=g1+g2; g=g1*g2                       # ga_n = n^2-n q+g
    R={}
    for n in range(N-1,0,-1):
        rho=-((n*n-n*q+g)*(be(n)+al(n)*rho).inv())
        if n<=last: R[n]=rho
    P0,P1=T(Z),T(acb(1)); out=[]
    for n in range(last):                  # P_{n+1} = -(be_n P_n + al_{n-1} ga_n P_{n-1})
        P2=-(be(n)*P1) if n==0 else -(be(n)*P1+al(n-1)*(n*n-n*q+g)*P0)
        P0,P1=P1,P2; out.append(P1-al(n)*R[n+1]*P0)
    return out
def om(b): return ((1-b)*(1+b).inv()).sqrt()*acb(.5)
class Cell:
    def __init__(s,b,sv,H1,H2,m,n0,G=(0.,0.),rho=.1,N=None,newton=3):
        s.b,s.s,s.H,s.m,s.rho=b,sv,(H1,H2),m,rho; one=acb(1)
        O=.5*math.sqrt((1-b)/(1+b)); s.N=N or int(max(150,(9/(4*math.sqrt(2*(sv*m*O)**2*b/(m+1)*2)))**2))
        def ev(n0,g,h1,h2,r):
            B=T(acb(b),(acb(h1),Z,Z)); S=T(acb(sv),(Z,acb(h2),Z)); nu=T(acb(n0),(acb(g[0]*h1),acb(g[1]*h2),acb(r)))
            for _ in range(8):
                try: return fraction(B,S,nu,m,s.N)
                except ValueError: s.N=s.N*3//2
            raise ArithmeticError('tail')
        for _ in range(newton):                       # centre and slopes from the model itself
            f=ev(n0,(0.,0.),1e-7,1e-7,1e-7)[0]; d=f.l[2]/acb(1e-7); st=float((-f.c/d).real.mid()); n0+=max(-.15,min(.15,st))
            if abs(st)<1e-6: break
        if newton: G=tuple(float('%.5g'%float((-f.l[i]/acb(1e-7)/d).real.mid())) for i in (0,1))
        s.n0,s.G=n0,G
        for _ in range(6):
            try:
                s.q=9.
                for i,f in enumerate(ev(n0,G,H1,H2,s.rho),1):
                    q=(U(f.c)+U(f.l[0])+U(f.l[1])+f.e)*INF/D(f.l[2])*INF
                    if q<s.q: s.q,s.f,s.n=q,f,i
                if s.q<.9: break
            except ZeroDivisionError: pass
            s.rho*=.6
        else: raise ArithmeticError('Rouche')
        # f(x3)=c+l3 x3+error: no zero for q<|x3|<=1 ; exactly one zero |x3|<=q (error bound does not depend on x3)
        s.r=s.q*s.rho*INF
    def nu_ball(s,x1,x2,extra=0.):
        r=s.r+extra; return acb(s.n0)+acb(s.G[0]*s.H[0])*x1+acb(s.G[1]*s.H[1])*x2+acb(arb(0,r),arb(0,r))
    def check(s,frac):
        """on the real sub-cell |x1|,|x2|<=frac: ball for w*/(m Om_H), and real part of d w*/d s >0"""
        x=acb(arb(0,frac)); b=acb(s.b)+acb(s.H[0])*x; sv=acb(s.s)+acb(s.H[1])*x; O=(((1-b)/(1+b)).sqrt())/2
        mu=s.m*sv*O; nu=s.nu_ball(x,x); k=2*mu*mu/(nu+(nu*nu+8*mu*mu).sqrt()); w=(k*(nu+k)).sqrt()
        ratio=sv*(1-(k/mu)**2).sqrt(); dn=(abs(s.G[1])+s.r/(1-frac)/s.H[1])*INF if s.H[1] else 0
        den=4*k+nu; dw=mu/w*(1-2*k/den)*s.m*O+k*k/(w*den)*acb(arb(0,dn),arb(0,dn))
        return ratio,dw,w
FR=.75                       # real cell = 3/4 of the polydisc
def ref(c,b,s): return c['n']+c['g'][0]*(b-c['b'])+c['g'][1]*(s-c['s'])
def linked(c,d,b,s): return any(abs(ref(c,b,s)-ref(d,b,s))+p['r']*(1+1e-6)+1e-9<q['rho'] for p,q in ((c,d),(d,c)))
def recheck(d):
    """re-certifies one stored cell; True or a reason"""
    ctx.prec=90
    mk=lambda rho:Cell(d['b'],d['s'],d['H'][0],d['H'][1],1,d['n'],tuple(d['g']),rho=rho,N=d['N'],newton=0)
    try: c=mk(d['rho'])
    except (ArithmeticError,ZeroDivisionError,AssertionError) as e: return 'no zero certified: '+(str(e) or 'model')
    if c.rho!=d['rho']: return 'Rouche inequality fails on the disc |nu-ref|=%g'%d['rho']
    for q in (.45,.2,.09):
        try: e=mk(q*d['rho'])
        except (ArithmeticError,ZeroDivisionError,AssertionError): break
        if e.rho!=q*d['rho'] or e.r>=c.r: break
        c=e
    if not c.r<=d['r']*(1+1e-6): return 'radius r'
    ra,dw,w=c.check(FR); z=-1 if ra.real<1 else 1 if ra.real>1 else 0
    if d['z']: return True if z==d['z'] else 'side of the threshold'
    return True if dw.real>0 else 'slope'                          # threshold cells: positive slope
def logic(rows,slo,shi):
    """cover of the rectangle, order of the marks z, links; number of violations"""
    bad=0; e=1e-12
    for i,R in enumerate(rows):
        C=R['cells']; lo=lambda c:c['s']-FR*c['H'][1]; hi=lambda c:c['s']+FR*c['H'][1]; z=[c['z'] for c in C]
        bad+=bool(i and R['bL']!=rows[i-1]['bR'])+(lo(C[0])>slo+e)+(hi(C[-1])<shi)+(z!=sorted(z) or z[0]!=-1 or z[-1]!=1)
        for j,c in enumerate(C):
            bad+=(c['b']-FR*c['H'][0]>R['bL']+e)+(c['b']+FR*c['H'][0]<R['bR']-e)+(not c['r']<c['rho'])
            if j: bad+=(lo(c)>hi(C[j-1])+e)+(not linked(c,C[j-1],R['bL'],lo(c)))
        if i: bad+=not linked(C[0],rows[i-1]['cells'][0],R['bL'],slo+.001)
    return bad
if __name__=='__main__':
    import sys,json,os,time
    here=os.path.dirname(os.path.abspath(__file__)); wd,secs=sys.argv[1],float(sys.argv[2]); T0=time.time(); st=os.path.join(wd,'region_f1.state'); rows=[json.loads(l) for l in open(here+'/data/region_f1.jsonl')]
    k=int(open(st).read()) if os.path.exists(st) else 0
    while k<len(rows) and time.time()-T0<secs:
        for c in rows[k]['cells']:
            v=recheck(c)
            if v is not True: print('RESULT region F1 FAIL cell b=%g s=%g: %s'%(c['b'],c['s'],v)); sys.exit(1)
        k+=1; open(st,'w').write(str(k))
    if k<len(rows): print('PARTIAL %d of %d columns'%(k,len(rows))); sys.exit(0)
    A=[c for R in rows for c in R['cells']]; bad=logic(rows,.7,1.05); b1,b2=rows[0]['bL'],rows[-1]['bR']; Z=[c for c in A if c['z']==0]
    print('RESULT region F1: %d cells in %d columns certified, b in [%.6f,%.6f] (a in [%.6f,%.6f]), mu/Om in [0.70,1.05], cover and links: %d violations, smallest rho %.3f, threshold cells mu/Om in [%.4f,%.4f] %s'%(len(A),len(rows),b1,b2,math.sqrt(1-b2*b2),math.sqrt(1-b1*b1),bad,min(c['rho'] for c in A),min(c['s']-FR*c['H'][1] for c in Z),max(c['s']+FR*c['H'][1] for c in Z),'FAIL' if bad else 'OK'))
