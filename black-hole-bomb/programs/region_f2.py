#!/usr/bin/env python3
"""Region program F2, written separately from F1 and without its code: double-precision first-order models with explicit rounding
terms, no ball library (python-flint only for the angular eigenvalue, from a tridiagonal matrix instead of a power series).
Model (c,l,e): |f(x)-c-l.x|<=e for all complex |x_i|<=1;  b=b0+H1 x1, s=s0+H2 x2, nu=n0+g1 H1 x1+g2 H2 x2+rho x3.
D_M=P_M-al_{M-1}rho_M P_{M-1} (its zeros are the modes). |c|+|l1|+|l2|+e<|l3| -> exactly one zero |x3|<=q, analytic in (b,s).
Real cells are |x1|,|x2|<=3/4; d(nu*-ref)/ds by Cauchy.  Same recurrence as F1, own arithmetic, eigenvalue and cells.
usage: region_f2.py WORKDIR SECONDS   re-certifies every cell of data/region_f2.jsonl (resumes) and then checks cover and links"""
import sys,json,time,math,os,cmath
from flint import arb,acb,ctx
ctx.prec=64; UP=1+1e-13; EPS=1e-14; FR=.75
up=lambda z:acb(z).abs_upper()
def cb(r): r=arb(r).abs_upper(); return acb(arb(0,r),arb(0,r))
def lam_ball(c2,m):   # -Lap-c2 cos^2 in associated Legendre functions, tridiagonal, ball fixed point; Lam-m(m+1), |.|<=|c2|
    C=up(c2); assert C<.8; A=lambda l:arb(l*l-m*m)/(4*l*l-1); x=cb(C)
    for _ in range(40):
        T=cb(C*C/16/((m+16)*(m+17)-m*(m+1)-3))
        for l in range(m+14,m,-2): T=c2*c2*A(l-1)*A(l)/(l*(l+1)-m*(m+1)-c2*(A(l)+A(l+1))-x-T)
        y=-c2*(A(m)+A(m+1))-T
        if not (y.real.rad()+y.imag.rad()<x.real.rad()+x.imag.rad()): break
        x=y
    return x
class M:
    __slots__=('c','l','e','L','A')
    def __init__(s,c,l=(0j,0j,0j),e=0.):
        s.c=complex(c); s.l=l; s.e=e; s.L=(abs(l[0])+abs(l[1])+abs(l[2]))*UP; s.A=(abs(s.c)+s.L+e)*UP   # A>=sup|f|
    def __add__(s,o):
        if not isinstance(o,M): return M(s.c+o,s.l,(s.e+EPS*(s.A+abs(o)))*UP)
        p,q=s.l,o.l; return M(s.c+o.c,(p[0]+q[0],p[1]+q[1],p[2]+q[2]),(s.e+o.e+EPS*(s.A+o.A))*UP)
    __radd__=__add__
    def __neg__(s): p=s.l; return M(-s.c,(-p[0],-p[1],-p[2]),s.e)
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        p=s.l
        if not isinstance(o,M): return M(s.c*o,(p[0]*o,p[1]*o,p[2]*o),(s.e*abs(o)+EPS*s.A*abs(o))*UP)
        q=o.l; c,d=s.c,o.c
        return M(c*d,(c*q[0]+d*p[0],c*q[1]+d*p[1],c*q[2]+d*p[2]),(s.L*o.L+s.A*o.e+o.A*s.e+EPS*s.A*o.A)*UP)
    __rmul__=__mul__
    def inv(s):
        X=(s.L+s.e)*UP; m=abs(s.c)/UP
        if not X<m: raise ZeroDivisionError
        i=1/s.c; j=-i*i; p=s.l; return M(i,(j*p[0],j*p[1],j*p[2]),(s.e/m/m+X*X/(m*m*(m-X))+EPS*m/(m-X)/m)*UP)
    def sqrt(s):
        X=(s.L+s.e)*UP; m=abs(s.c)/UP; y=X/m*UP
        if not (y<.8 and s.c.real>0): raise ZeroDivisionError
        q=s.c**.5; q=q if q.real>0 else -q; h=.5/q; p=s.l; a=abs(q); return M(q,(h*p[0],h*p[1],h*p[2]),(s.e/(2*a)+a*y*y/(8*(1-y))+EPS*a*2)*UP)
def lam_model(z,m):
    c=acb(z.c.real,z.c.imag); X=(z.L+z.e)*UP; R=.9-abs(z.c); y=X/R*UP; assert 0<R and y<.5
    h=arb(2)**-12; d=(lam_ball(c+h,m)-lam_ball(c-h,m))/(2*h)+cb(arb(.9)*h*h/arb(R)**3*2); v=lam_ball(c,m)
    f=lambda x:complex(float(x.real.mid()),float(x.imag.mid())); er=lambda x:float((x.real.rad()+x.imag.rad()).upper())*UP+1e-17; dc=f(d); p=z.l
    return M(f(v),(dc*p[0],dc*p[1],dc*p[2]),(er(v)+er(d)*X+abs(dc)*z.e+.9*y*y/(1-y)+EPS*(X+abs(f(v))))*UP)
def basics(b,s,nu,m):
    O=(((1-b)*(1+b)).sqrt())*(2*(1+b)).inv(); mu=(m*s)*O; kap=2*mu*(nu+(nu*nu+8*(mu*mu)).sqrt()).inv(); k=kap*mu; cs=((1-kap)*(1+kap)).sqrt(); return O,mu,k,cs,mu*cs
def coeffs(b,s,nu,m):
    O,mu,k,cs,w=basics(b,s,nu,m); a=2*(O*(1+b)); ph=2*m*(O*((s*cs-1)*b.inv()-1)); is2=1j*(2*w+ph); vv=nu+2j*w; u=w+1j*k; kb=k*b; ka=k*a
    lam=lam_model(-(ka*ka),m); c3=2*(b*(u*u))-2j*(u*vv)+ka*ka-2j*m*ka-lam-(m*(m+1)+1)+vv-2*kb+1j*(ph*(1-vv))
    return is2,2*is2-2+2*nu-4*kb,c3,vv,nu+1j*ph,kb
def tail_ok(is2,b1,c3,g1,g2,kb,N):
    B1=b1-4;B0=b1-2+c3;c0=1-is2;A1=2-is2;G1=2-(g1+g2);G0=(1-g1)*(1-g2); e3=16*kb
    e2=-2*(B0+c3)+b1*B1-4*(G0+c0+A1*G1); e1=b1*B0+c3*B1-4*(A1*G0+c0*G1); e0=c3*B0-4*(c0*G0)
    r1=(e2.A/N+e1.A/N/N+e0.A/N**3)*UP; d1=(b1.A/N+c3.A/N/N)/2*UP; d2=(B1.A/N+B0.A/N/N)/2*UP; dd=(d1+d2+d1*d2)*UP
    if not dd<.5: return False
    rest=(r1+(e3.A+r1)*dd/(1-dd))*UP; rad=(e3.L+e3.e)*UP; L=e3.c.real-rad-rest; K=abs(e3.c.imag)+rad+rest
    return L>0 and K*K*(1+1e-9)<16*L*N
def models(b0,H1,s0,H2,n0,G,rho,m,N,last=3):
    b=M(b0,(H1+0j,0j,0j),1e-17); s=M(s0,(0j,H2+0j,0j),1e-16); nu=M(n0,(G[0]*H1+0j,G[1]*H2+0j,rho+0j),1e-16); C=coeffs(b,s,nu,m); is2,b1,c3,g1,g2,kb=C
    if not is2.c.real+is2.L+is2.e<1: raise ArithmeticError('al')      # al_j has no zero, j>=0
    while not tail_ok(*C,N):
        N=N*5//4
        if N>6000: raise ArithmeticError
    al=lambda n:(n+1)*((n+1)-is2); be=lambda n:n*b1+c3-2*n*n; q=g1+g2; g=g1*g2; ga=lambda n:g-n*q+n*n
    A=-1*(al(N-1)*ga(N))*(be(N-1)*be(N)).inv(); w=M(A.c,A.l,(A.e+A.A)*UP); r=be(N-1)*w*al(N-1).inv(); R={}
    for n in range(N-1,0,-1):
        r=-1*(ga(n)*(be(n)+al(n)*r).inv())
        if n<=last: R[n]=r
    p0,p1=M(0),M(1); out=[]
    for n in range(last):
        t=-1*(be(n)*p1); 
        if n: t=t-al(n-1)*ga(n)*p0
        p0,p1=p1,t; out.append(p1-al(n)*R[n+1]*p0)
    return out,N
def cell(b0,H1,s0,H2,n0,G,m,rhos=(.1,.06,.035,.02),N=150):
    best=None; ctx.prec=64
    for rho in rhos:
        try: D,N=models(b0,H1,s0,H2,n0,G,rho,m,N)
        except (ZeroDivisionError,ArithmeticError): continue
        q=min((abs(f.c)+abs(f.l[0])+abs(f.l[1])+f.e)*UP/abs(f.l[2])*UP for f in D)
        if q<.9:
            if best is None: best=[rho,q*rho*UP]
            elif q*rho<best[1]: best[1]=q*rho*UP
            else: break
        elif best: break
    if best is None: return None
    rho,r=best; b=M(b0,(FR*H1+0j,0j,0j),1e-17); s=M(s0,(0j,FR*H2+0j,0j),1e-16); nu=M(n0,(G[0]*H1*FR+0j,G[1]*H2*FR+0j,0j),r+1e-16)
    O,mu,k,cs,w=basics(b,s,nu,m); ra=s*cs; x=(ra.L+ra.e)*UP; lo,hi=ra.c.real-x,ra.c.real+x; di=(4*k+nu).inv()
    sl=mu*w.inv()*(1-2*(k*di))*(m*O)+(k*k*di*w.inv())*M(G[1],(0j,0j,0j),r/((1-FR)*H2)*UP); pos=sl.c.real-sl.L-sl.e>0
    z=-1 if hi<1-1e-12 else 1 if lo>1+1e-12 else 0
    if z==0 and not pos: return None
    return dict(b=b0,s=s0,H=(H1,H2),n=n0,g=G,rho=rho,r=r,z=z,ratio=(lo,hi),N=N)
def ref(c,b,s): return c['n']+c['g'][0]*(b-c['b'])+c['g'][1]*(s-c['s'])
def linked(c,p,b,s): return any(abs(ref(c,b,s)-ref(p,b,s))+q['r']+1e-12<t['rho'] for q,t in ((c,p),(p,c)))
def logic(rows,slo,shi):
    bad=0; e=1e-12; zl=[9.,0.]
    for i,R in enumerate(rows):
        C=R['cells']; z=[c['z'] for c in C]
        if i and R['bL']!=rows[i-1]['bR']: bad+=1
        if not(C[0]['s']-FR*C[0]['H'][1]<=slo+e and C[-1]['s']+FR*C[-1]['H'][1]>=shi): bad+=1
        if z!=sorted(z) or z[0]!=-1 or z[-1]!=1: bad+=1
        for j,c in enumerate(C):
            if not(c['b']-FR*c['H'][0]<=R['bL']+e and c['b']+FR*c['H'][0]>=R['bR']-e and c['r']<c['rho']): bad+=1
            if c['z']==0: zl=[min(zl[0],c['s']-FR*c['H'][1]),max(zl[1],c['s']+FR*c['H'][1])]
            if j:
                p=C[j-1]; l=c['s']-FR*c['H'][1]
                if l>p['s']+FR*p['H'][1] or not linked(c,p,R['bL'],l): bad+=1
        if i and not linked(C[0],rows[i-1]['cells'][0],R['bL'],slo+1e-4): bad+=1
    return bad,zl
if __name__=='__main__':
    here=os.path.dirname(os.path.abspath(__file__)); wd,secs=sys.argv[1],float(sys.argv[2]); T0=time.time(); st=os.path.join(wd,'region_f2.state')
    rows=[json.loads(l) for l in open(here+'/data/region_f2.jsonl')]; k=int(open(st).read()) if os.path.exists(st) else 0
    while k<len(rows) and time.time()-T0<secs:
        for c in rows[k]['cells']:
            v=cell(c['b'],c['H'][0],c['s'],c['H'][1],c['n'],tuple(c['g']),1)
            if v is None or v['rho']!=c['rho'] or v['z']!=c['z'] or v['r']>c['r']*(1+1e-9): print('RESULT region F2 FAIL cell b=%g s=%g'%(c['b'],c['s'])); sys.exit(1)
        k+=1; open(st,'w').write(str(k))
    if k<len(rows): print('PARTIAL %d of %d columns'%(k,len(rows))); sys.exit(0)
    A=[c for R in rows for c in R['cells']]; bad,zl=logic(rows,.7,1.05); b1,b2=rows[0]['bL'],rows[-1]['bR']
    print('RESULT region F2: %d cells in %d columns certified, b in [%.6f,%.6f] (a in [%.6f,%.6f]), mu/Om in [0.70,1.05], cover and links: %d violations, smallest rho %.3f, threshold cells mu/Om in [%.4f,%.4f] %s'%(len(A),len(rows),b1,b2,math.sqrt(1-b2*b2),math.sqrt(1-b1*b1),bad,min(c['rho'] for c in A),zl[0],zl[1],'FAIL' if bad else 'OK'))
