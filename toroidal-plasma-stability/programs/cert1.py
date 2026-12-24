# RIGOROUS, program 1 (ball arithmetic, python-flint, 128 bits). Usage: cert1.py exA.json | exB.json | exC.json
# Equilibrium psi=(al r+1-al)z+(k2/4)(r-1)^2+d(r ln r-r+1)<=psib, r=R^2, z=Z^2, F^2=F0^2-2A psi, p=P(psib-psi), P=2(al+k2), A=2(1-al)+4d.
# Shows C(r,z,u)>c0 for the whole plasma and all u=1/F0^2 in [0,1/F2min]: bisection, mean value form (forward differentiation),
# derivatives of m0 and G inside C written out by hand; L=ln r/(r-1) and its derivatives enclosed by monotonicity.
import json,os
import sys, time, resource
from flint import arb, ctx, fmpq
ctx.prec=128
def frac(t): a=(t.split('/')+['1'])[:2]; return fmpq(int(a[0]),int(a[1]))
def load(fn):
    global al,k2,d,P,A,psib,rl,rh,ZB,c0,UMAX,mono,mu0,name
    e=json.load(open(fn if os.path.exists(fn) else os.path.join(os.path.dirname(os.path.abspath(__file__)),fn)))
    al,k2,d,psib,rl,rh,ZB=[frac(e[k]) for k in ('al','k2','d','psib','rl','rh','ZB')]; name=e['name']
    P=2*(al+k2); A=2*(1-al)+4*d; mu0=A+P; UMAX=1/frac(e['F2min']); c0=arb(frac(e['c0'])); mono=[(a,b,frac(c)) for a,b,c in e['m1']]
def Q(x): return arb(x)
def ball(lo,hi): return arb(lo).union(arb(hi))
def Lk(r):  # r exact fmpq: L,L',L'',L''' with x L=ln r
    x=r-1
    if x==0: return [arb(1),arb(-1)/2,arb(2)/3,arb(-3)/2]
    R=arb(r); X=arb(x); L=R.log()/X; L1=(1/R-L)/X; L2=(-1/R**2-2*L1)/X; return [L,L1,L2]
class D:  # value and gradient (r,z,u)
    __slots__=('v','g')
    def __init__(s,v,g): s.v=v; s.g=g
    def __add__(s,o):
        if isinstance(o,D): return D(s.v+o.v,[p+q for p,q in zip(s.g,o.g)])
        return D(s.v+o,s.g)
    __radd__=__add__
    def __neg__(s): return D(-s.v,[-p for p in s.g])
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if isinstance(o,D): return D(s.v*o.v,[p*o.v+s.v*q for p,q in zip(s.g,o.g)])
        return D(s.v*o,[p*o for p in s.g])
    __rmul__=__mul__
    def inv(s): w=1/s.v; return D(w,[-p*w*w for p in s.g])
    def __truediv__(s,o): return s*o.inv() if isinstance(o,D) else s*(1/arb(o))
    def __rtruediv__(s,o): return s.inv()*o
    def sqrt(s): w=s.v.sqrt(); return D(w,[p/(2*w) for p in s.g])
O=arb(0); I=arb(1); f=lambda p,q=1:arb(fmpq(p,q))
def pw(x,n):
    y=arb(1)
    for _ in range(n): y=x*y
    return y
def Cfun(r,z,u,L,L1,su,eta):   # L,L1,eta: D objects
    x=r-1; K1=L+r*L1; Ux=x*arb(k2/4)+arb(d)*(r*L-1); U=x*Ux; Y=arb(k2/2)+arb(d)*L; w2=arb(al)*r+arb(1-al)
    psi=w2*z+U; ph=(1-arb(2*A)*u*psi).sqrt(); pU=(1-arb(2*A)*u*U).sqrt(); a2=arb(2*A*mu0)
    den=1+pU; Nn=arb(P)+a2*u*Ux/den; Dn=2*r*Y; m0=Nn/Dn
    pU1=-(arb(A)*u*(x*Y))/pU; Ux1=arb(k2/4)+arb(d)*K1
    Nn1=a2*u*(Ux1/den-Ux*pU1/(den*den)); Dn1=2*Y+2*arb(d)*r*L1; m01=(Nn1*Dn-Nn*Dn1)/(Dn*Dn)
    m1=D(O,[O,O,O]); m1r=m1; m1z=m1
    for (i,k,cf) in mono:
        cf=arb(cf); m1=m1+cf*(pw(x,i)*pw(z,k))
        if i: m1r=m1r+(cf*i)*(pw(x,i-1)*pw(z,k))
        if k: m1z=m1z+(cf*k)*(pw(x,i)*pw(z,k-1))
    m=m0+z*m1; mr=m01+z*m1r; h=arb(al)*z+x*Y
    s=pU+ph; G=arb(mu0*A)*u/s; Gz=G*arb(A)*u*w2/(ph*s)
    B=G-(r/w2)*(arb(al)*m0+h*m1); Bz=Gz-(r/w2)*(arb(al)*m1+h*m1z)
    kk=arb(mu0)-arb(A)/ph
    lam=(-2)*mr-(B+2*z*Bz)/r+arb(A*A)*u/(ph*ph*r)
    return lam-m*m-(z*B*B+u*kk*kk)/(r*eta)
def inputs(rlo,rhi,zlo,zhi,ulo,uhi,ZB):
    A,B_=Lk(rlo),Lk(rhi) if rhi!=rlo else None
    if B_ is None: B_=A
    # L decreasing, L' increasing, L'' decreasing (L=int_0^1 dt/(1+t x) is completely monotone)
    L=A[0].union(B_[0]); L1=A[1].union(B_[1]); L2=A[2].union(B_[2])
    r=D(ball(rlo,rhi),[I,O,O]); z=D(ball(zlo,zhi),[O,I,O]); u=D(ball(ulo,uhi),[O,O,I])
    # eta=1-((A+P)/pi) sqrt(u) 2 ZB
    k=arb(2*mu0*ZB)/arb.pi(); su=arb(ulo).sqrt().union(arb(uhi).sqrt()); eta=1-k*su
    return r,z,u,D(L,[L1,O,O]),D(L1,[L2,O,O]),su,eta,k
def Cbox(b,ZB):
    rlo,rhi,zlo,zhi,ulo,uhi=b
    # mean value form in (r,z); in u: value over the u-interval through v=sqrt(u) handled by using eta at the worst end
    r,z,u,L,L1,su,eta,k=inputs(rlo,rhi,zlo,zhi,ulo,uhi,ZB)
    etaw=1-k*arb(uhi).sqrt()            # smallest eta: lower bound for C since the term -( )/eta has a fixed sign
    E=D(etaw,[O,O,O]); g=Cfun(r,z,u,L,L1,su,E).g
    rm,zm,um=(rlo+rhi)/2,(zlo+zhi)/2,(ulo+uhi)/2
    r0,z0,u0,L0,L10,s0,_,_=inputs(rm,rm,zm,zm,um,um,ZB); c=Cfun(r0,z0,u0,L0,L10,s0,E).v
    return c+g[0]*(r.v-arb(rm))+g[1]*(z.v-arb(zm))+g[2]*(u.v-arb(um)), g, c, (rhi-rlo,zhi-zlo,uhi-ulo)
def Uval(t): R=arb(t); X=R-1; return arb(k2/4)*X*X+arb(d)*(R*R.log()-R+1)
def psimin(b):
    rlo,rhi,zlo=b[0],b[1],b[2]; Um=arb(0) if rlo<=1<=rhi else Uval(rlo if rlo>1 else rhi)
    return arb(al*rlo+1-al)*arb(zlo)+Um
if __name__=="__main__":
    load(sys.argv[1]); t0=time.time(); pb=arb(psib)
    # U convex (k2,d>=0), U(1)=U'(1)=0; U(rl)>psib, U(rh)>psib, w2>0: the plasma lies in [rl,rh]; w2 ZB^2+U>psib for all r: |Z|<ZB
    assert k2>=0 and d>0 and al*rl+1-al>0 and Uval(rl)>pb and Uval(rh)>pb and rl<1<rh
    N=4000
    for i in range(N): assert psimin((rl+(rh-rl)*i/N,rl+(rh-rl)*(i+1)/N,ZB*ZB))>pb
    em=1-arb(2*mu0*ZB)/arb.pi()*arb(UMAX).sqrt(); assert em>f(3,10); print('example',name,'P',P,'A',A,'chord bound Z_max <',ZB,'ok; eta >=',em.str(6))
    stack=[]; nr,nz,nu=16,4,2; zmax=ZB*ZB
    for i in range(nr):
        for j in range(nz):
            for k in range(nu): stack.append((rl+(rh-rl)*i/nr,rl+(rh-rl)*(i+1)/nr,zmax*j/nz,zmax*(j+1)/nz,UMAX*k/nu,UMAX*(k+1)/nu))
    done=out=0; low=9.0; n=0; mind=1
    while stack:
        b=stack.pop(); n+=1
        if psimin(b)>pb: out+=1; continue
        try: v,g,c,w=Cbox(b,ZB)
        except Exception: v=None
        if v is not None and v.is_finite() and v>c0: done+=1; low=min(low,float(v.lower())); continue
        # split the direction with the largest contribution
        if v is not None and v.is_finite(): wt=[float(abs(gi).upper())*float(x.p)/float(x.q) for gi,x in zip(g,w)]
        else: wt=[float(x.p)/float(x.q)*s for x,s in zip((b[1]-b[0],b[3]-b[2],b[5]-b[4]),(1,2,10))]
        k=wt.index(max(wt)); lo,hi=b[2*k],b[2*k+1]; mid=(lo+hi)/2; mind=min(mind,float((hi-lo).p)/float((hi-lo).q))
        if mind<1e-7 or n>600000: print('STOP at box',[float(x.p)/float(x.q) for x in b],v); print('RESULT cert1 FAIL'); sys.exit(1)
        stack.append(b[:2*k]+(lo,mid)+b[2*k+2:]); stack.append(b[:2*k]+(mid,hi)+b[2*k+2:])
    print('boxes proved',done,'outside',out,'visited',n,'smallest lower bound %.5f'%low,'time %.1f'%(time.time()-t0),'rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
    print('RESULT cert1 OK: example',name,'C >',c0.str(5),'for all F0^2 >=',1/UMAX)
