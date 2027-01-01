"""Toric code, exact over F2; shares nothing with two_sheets.py and uses no glued surface.
DUALITY read off directly, two tests.
(x) OPERATORS. A Pauli-type x in R(L^c)' is a product q of Paulis in L, possibly infinite, with finitely many violated terms, the same as those of
some finite c. Duality up to eps: some finite u in L_eps, r<2n, acts like x on all b|0>, b in b(n): u = q inside b(n) and u violates the same terms.
Printed: log2 of the number of classes of q on b(n) for which there is no u.
(v) VACUUM VECTOR ONLY (b = 1), weaker: it does not see an x with x|0> = |0>. c = Pauli operator in b(n) whose vector c|0> has the same expectations as |0> on A(L^c).  Duality says
c|0> = +-u|0> with u in L_eps inside b(2n).  Printed: log2 of the number of classes of c modulo (stabilisers)*(operators in L_eps, r<2n);
0 = no counterexample of this kind, >0 = failure.  Second part: I(A:C|B) in bits, A = far part of the cone, B = arms with or without belt."""
import math,resource,sys
N=17; AP=(0.13,0.27)
E=[];ix={}
for x in range(-N,N+1):
    for y in range(-N,N+1):
        for d,(a,b) in enumerate(((1,0),(0,1))):
            if x+a<=N and y+b<=N: ix[x,y,d]=len(E); E.append((x+a/2-AP[0],y+b/2-AP[1]))
pol=[(math.hypot(*p),math.atan2(p[1],p[0])) for p in E]
star=[sum(1<<ix[k] for k in ((x,y,0),(x-1,y,0),(x,y,1),(x,y-1,1))) for x in range(-N+1,N) for y in range(-N+1,N)]
plaq=[sum(1<<ix[k] for k in ((x,y,0),(x,y+1,0),(x,y,1),(x+1,y,1))) for x in range(-N,N) for y in range(-N,N)]
mask=lambda f:sum(1<<i for i,(r,t) in enumerate(pol) if f(r,t))
def echelon(rows,B=None):
    B={} if B is None else B
    for r in rows:
        while r:
            k=r.bit_length()
            if k in B: r^=B[k]
            else: B[k]=r; break
    return B
def inside(gens,Y):
    """basis of the elements of the span that are supported in Y"""
    s=len(E); B={}; out=[]
    for g in gens:
        r=((g&~Y)<<s)|(g&Y)
        while r>>s:
            k=r.bit_length()
            if k in B: r^=B[k]
            else: B[k]=r; r=0
        if r: out.append(r)
    return out
def perp(rows,Y):
    """all vectors on Y orthogonal to the rows"""
    B=echelon([r&Y for r in rows]); ks=sorted(B)
    for k in ks:                                     # reduced form
        for j in ks:
            if j>k and B[j]>>(k-1)&1: B[j]^=B[k]
    piv={k-1 for k in ks}; out=[]
    for i in range(len(E)):
        if Y>>i&1 and i not in piv:
            v=1<<i
            for k in ks:
                if B[k]>>i&1: v|=1<<(k-1)
            out.append(v)
    return out
def defect(L,Leps,n):
    near=mask(lambda r,t:r<n); Lc=mask(lambda r,t:not L(r,t)); F=mask(lambda r,t:Leps(r,t) and r<2*n); res=[]
    for own,other in ((star,plaq),(plaq,star)):
        C=perp(inside(other,Lc),near)
        assert all(bin(c&z).count('1')%2==0 for c in C[:40] for z in inside(other,Lc)[:40])
        B=echelon([g&~F for g in own]); a=len(B); echelon([c&~F for c in C],B); res.append(len(B)-a)
    return tuple(res)
dist=lambda t,a:abs((t-a+math.pi)%(2*math.pi)-math.pi)
cone=lambda a,w:(lambda r,t:dist(t,a)<w)
OR=lambda *f:(lambda r,t:any(g(r,t) for g in f))
MIN=lambda f,g:(lambda r,t:f(r,t) and not g(r,t))
def disc(a,rho,s): return lambda r,t:math.hypot(r*math.cos(t)-a*math.cos(0),r*math.sin(t))<s
e=.35; n=7
def opdefect(L,Le,n,R):
    near=[r<n for r,t in pol]; res=[]
    for other in (plaq,star):
        def span(reg,ok):
            """(q on b(n), violated terms of q) for all q in reg whose violated terms among the allowed ones are those of some c in b(n)"""
            ex=[0]*len(E)
            for j,z in enumerate(other):
                if ok(z):
                    for i in BITS(z): ex[i]|=1<<j
            e0=len(E); s=e0+len(other)               # fields: terms to be cancelled by c | violated terms of q that touch b(n) | q on b(n)
            touch=sum(1<<j for j,z in enumerate(other) if any(near[i] for i in BITS(z)))
            rows=[(ex[i]<<s)|((ex[i]&touch)<<e0)|((1<<i) if near[i] else 0) for i in range(e0) if reg[i]]+[ex[i]<<s for i in range(e0) if near[i]]
            B={}; out=[]
            for r in rows:
                while r>>s:
                    k=r.bit_length()
                    if k in B: r^=B[k]
                    else: B[k]=r; r=0
                if r: out.append(r)
            return out
        Q=span([L(*q) and q[0]<R for q in pol],lambda z:all(pol[i][0]<R for i in BITS(z)))
        U=span([Le(*q) and q[0]<2*n for q in pol],lambda z:True)
        B=echelon(U); a=len(B); echelon(Q,B); res.append(len(B)-a)
    return tuple(res)
def BITS(z):
    while z: k=z&-z; yield k.bit_length()-1; z^=k
def show(name,L,Le,want):
    d=opdefect(L,Le,6,16); v=defect(L,Le,n)
    print('%-58s (x) %d %d expected %d %d %s | (v) %d %d'%((name,)+d+want+('ok' if d==want else 'OTHER THAN EXPECTED',)+v),flush=True)
def far(a,w,s0):                                     # cone with axis a and its apex moved by s0 along the axis
    return lambda r,t:dist(math.atan2(r*math.sin(t)-s0*math.sin(a),r*math.cos(t)-s0*math.cos(a)),a)<w
bridge=lambda r,t:abs(r*math.sin(t))<1.3 and abs(r*math.cos(t))<5
show('one cone, half angle 0.6',cone(.1,.6),cone(.1,.6+e),(0,0))
show('one cone, half angle 0.6, skew axis 0.9',cone(.9,.6),cone(.9,.6+e),(0,0))
show('one wide cone, half angle 2.3',cone(.1,2.3),cone(.1,2.3+e),(0,0))
show('a cone with a FINITE hole (radius 2.6, then 1.4)',MIN(cone(0,.8),disc(4.5,0,2.6)),MIN(cone(0,.8+e),disc(4.5,0,1.4)),(0,0))
# Test (v) looks at the ground state vector only and is too weak: a loop from infinity to infinity inside L leaves it unchanged.
# Test (x) uses all local vectors b|0>, b in b(n). The expected values for (x) were fixed before the first run of this test.
show('two cones, common apex',OR(cone(.1,.5),cone(3.0,.5)),OR(cone(.1,.5+e),cone(3.0,.5+e)),(1,1))
show('a cone without an inner cone, common apex',MIN(cone(0,1.5),cone(0,.8)),MIN(cone(0,1.5+e),cone(0,.8-e)),(1,1))
show('three cones, common apex',OR(cone(0,.4),cone(2.1,.4),cone(-2.1,.4)),OR(cone(0,.4+e),cone(2.1,.4+e),cone(-2.1,.4+e)),(2,2))
two=OR(far(0,.5,2.5),far(math.pi,.5,2.5)); two2=OR(far(0,.5+e,2.5),far(math.pi,.5+e,2.5))
show('two cones with a gap',two,two2,(1,1))
show('two cones with a gap, skew axes 0.3 and 2.7',OR(far(.3,.5,2.5),far(2.7,.5,2.5)),OR(far(.3,.5+e,2.5),far(2.7,.5+e,2.5)),(1,1))
show('the same two cones with a bridge (one connected region)',OR(two,bridge),OR(two2,bridge),(1,1))
show('a cone without an inner cone that contains the apex',MIN(cone(0,1.5),far(0,.8,-3)),MIN(cone(0,1.5+e),far(0,.8-e,-3)),(1,1))
show('three cones with gaps',OR(*(far(k*2.1,.4,2.5) for k in (-1,0,1))),OR(*(far(k*2.1,.4+e,2.5) for k in (-1,0,1))),(2,2))
def S(f):
    Y=mask(f); return bin(Y).count('1')-len(inside(star,Y))-len(inside(plaq,Y))
def cmi(belt,L2=None,ball=True):
    w=.6; ang=lambda t:dist(t,0); cut=(lambda r,t:L2 is not None and L2(r,t))
    A=lambda r,t:ang(t)<w and 7<r<11
    Bm=lambda r,t:not cut(r,t) and ((w<=ang(t)<w+.75 and 3<r<14) or (belt and ang(t)>=w and 3<r<6.5))
    C=lambda r,t:not cut(r,t) and ang(t)>=w and r<15.5 and not Bm(r,t) or (ball and r<3)
    return S(OR(A,Bm))+S(OR(Bm,C))-S(Bm)-S(OR(A,Bm,C))
print('I(A:C|B) bits: arms and belt',cmi(True),'| arms only',cmi(False),'| belt interrupted by a second cone',cmi(True,cone(math.pi,.6)),'| the same three, C without the inner ball',cmi(True,None,False),cmi(False,None,False),cmi(True,cone(math.pi,.6),False))
print('edges',len(E),'peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
