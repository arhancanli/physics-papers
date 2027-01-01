# Exact check (python_flint ball arithmetic, 256 bits) of a stored dual field: every enclosure is rigorous, no rounding is ignored.
# With M = grad log phi0 + (r p1, z p2) the two needed inequalities, multiplied by positive weights, are polynomials in x,y on [0,1]^2
# (ball: x=r^2+z^2, y=z^2/x; cylinder: x=r^2, y=(2z/H)^2).  A polynomial is positive on a cell if all its Bernstein coefficients on the cell are positive.
#   B:  -r div(M/r) >= Lambda^2        A:  -r div(M/r) >= |M|^2
import json,sys,time,resource,random
from fractions import Fraction as Fr
from math import comb
import flint
from flint import arb,arb_mat,fmpq
flint.ctx.prec=256
def add(*ps):
    o={}
    for c,p in ps:
        c=Fr(c)
        for k,v in p.items(): o[k]=o.get(k,0)+c*v
    return {k:v for k,v in o.items() if v}
def mul(p,q):
    o={}
    for (a,b),v in p.items():
        for (c,d),w in q.items(): k=(a+c,b+d);o[k]=o.get(k,0)+v*w
    return o
ONE={(0,0):Fr(1)};X={(1,0):Fr(1)};Y={(0,1):Fr(1)};D_=add((1,ONE),(-1,X));T_=add((1,ONE),(-1,Y))
xdx=lambda p:{k:v*k[0] for k,v in p.items() if k[0]};ydy=lambda p:{k:v*k[1] for k,v in p.items() if k[1]}
def cheb(n):                                   # T_k(2u-1) as power coefficients
    t=[[1],[-1,2]]
    while len(t)<=n:
        a,b=t[-1],t[-2];c=[0]*(len(a)+1)
        for i,v in enumerate(a): c[i]-=2*v;c[i+1]+=4*v
        for i,v in enumerate(b): c[i]-=v
        t.append(c)
    return t
def polys(j,c,L):
    n=len(c[0]);t=cheb(n);p=[]
    for k in (0,1):
        o={}
        for a in range(n):
            for b in range(n):
                v=Fr(round(c[k][a][b]*10**6),10**6)
                if v:
                    for i,s in enumerate(t[a]):
                        for l,w in enumerate(t[b]): o[i,l]=o.get((i,l),0)+v*s*w
        p.append({k:v for k,v in o.items() if v})
    p1,p2=p;L2=Fr(str(L))**2;H2=Fr(str(j['H']))**2
    if j['kind']=='ball':
        E=add((2,mul(T_,add((1,xdx(p1)),(-1,ydy(p1))))),(1,p2),(2,mul(Y,xdx(p2))),(2,mul(T_,ydy(p2))))
        r2=mul(X,T_);z2=mul(X,Y);S=add((1,E),(4,p1),(1,mul(r2,mul(p1,p1))),(1,mul(z2,mul(p2,p2))))
        A=add((10,ONE),(-1,mul(D_,S)),(4,mul(r2,p1)),(4,mul(z2,p2)))
        U=add((2,D_),(4,X),(-1,mul(mul(D_,D_),add((1,E),(L2,ONE)))));P=add((4,mul(D_,D_)),(1,mul(r2,U)))
        wA=lambda x,y:1-x;wB=lambda x,y:x*(1-y)*(1-x)**2
        return [([A],),([P],[U])],wA,wB
    E=add((2,xdx(p1)),(1,p2),(2,ydy(p2)));S=add((1,E),(4,p1),(1,mul(X,mul(p1,p1))),(H2/4,mul(Y,mul(p2,p2))))
    b1=add((8,ONE),(4,mul(X,p1)),(Fr(-1,2),mul(D_,S)));b2=add((8/H2,ONE),(4,mul(Y,p2)),(Fr(-1,2),mul(T_,S)))
    A=add((1,mul(T_,b1)),(1,mul(D_,b2)));dd=mul(D_,D_)
    U=add((4,dd),(4,mul(X,X)),(-1,mul(mul(X,dd),add((1,E),(L2,ONE)))));P=add((1,mul(mul(T_,T_),U)),(1/H2,mul(mul(X,dd),add((8,T_),(16,Y)))))
    return [([A],[b1,b2]),([P],[U])],(lambda x,y:(1-x)*(1-y)),(lambda x,y:x*(1-x)**2*(1-y)**2)
q=lambda f:arb(fmpq(f.numerator,f.denominator))
class Poly:
    cache={}
    def __init__(s,p):
        s.nx=max(k[0] for k in p);s.ny=max(k[1] for k in p);s.C=arb_mat(s.nx+1,s.ny+1,[q(Fr(p.get((i,l),0))) for i in range(s.nx+1) for l in range(s.ny+1)])
    @classmethod
    def mat(k,n,a,w,tr):                       # Bernstein matrix of degree n for the interval [a,a+w]
        key=(n,a,w,tr)
        if key not in k.cache:
            U=arb_mat(n+1,n+1,[q(Fr(comb(i,m),comb(n,m))) for i in range(n+1) for m in range(n+1)]);V=arb_mat(n+1,n+1,[q(comb(l,m)*a**(l-m)*w**m) if l>=m else arb(0) for m in range(n+1) for l in range(n+1)])
            M=U*V;k.cache[key]=M.transpose() if tr else M
        return k.cache[key]
    def sign(s,x,y,w):                         # 1 positive on the cell, -1 negative at a corner of the cell, 0 undecided
        M=Poly.mat(s.nx,x,w,False)*s.C*Poly.mat(s.ny,y,w,True)
        if any(M[i,l]<0 for i in (0,s.nx) for l in (0,s.ny)): return -1
        return 1 if all(e>0 for e in M.entries()) else 0
def prove(j,c,L,depth=16,cells=6000):
    Poly.cache.clear();conds,_,_=polys(j,c,L);conds=[[[Poly(p) for p in alt] for alt in cd] for cd in conds];w=Fr(1,4);st=[(a*w,b*w,w,(0,1)) for a in range(4) for b in range(4)];n=0
    while st:
        x,y,w,todo=st.pop();n+=1;rest=[]
        for k in todo:
            s=[[p.sign(x,y,w) for p in alt] for alt in conds[k]]
            if s[0][0]<0: return False,n,'inequality %s fails at a corner of the cell (%s,%s)'%('AB'[k],float(x),float(y))
            if not any(all(v>0 for v in a) for a in s): rest.append(k)
        if rest:
            if w<Fr(1,2**depth) or n>cells: return False,n,'undecided at (%s,%s)'%(float(x),float(y))
            h=w/2;st+=[(x+a*h,y+b*h,h,tuple(rest)) for a in (0,1) for b in (0,1)]
    return True,n,''
def formula_test(j,c,L):                       # the polynomials against the definition of M, 50 digits, central differences
    import mpmath as mp
    mp.mp.dps=50;cd,wA,wB=polys(j,c,L);rd=random.Random(3);H=mp.mpf(str(j['H']));ball=j['kind']=='ball';n=len(c[0]);T=lambda k,u:mp.cos(k*mp.acos(u));worst=0
    lphi=lambda r,z:mp.log(r*r*((1-r*r-z*z) if ball else (1-r*r)*(H*H/4-z*z)))
    def M(r,z):
        h=mp.mpf(10)**-15;x,y=(r*r+z*z,z*z/(r*r+z*z)) if ball else (r*r,(2*z/H)**2);tx=[T(a,2*x-1) for a in range(n)];ty=[T(a,2*y-1) for a in range(n)]
        p=[mp.fsum(mp.mpf(round(c[k][a][b]*10**6))/10**6*tx[a]*ty[b] for a in range(n) for b in range(n) if c[k][a][b]) for k in (0,1)]
        return (lphi(r+h,z)-lphi(r-h,z))/(2*h)+r*p[0],(lphi(r,z+h)-lphi(r,z-h))/(2*h)+z*p[1]
    for _ in range(4):
        r=mp.mpf(rd.uniform(.1,.7));z=mp.mpf(rd.uniform(.1,.9))*(mp.mpf('.65') if ball else H/2);h=mp.mpf(10)**-9;m=M(r,z)
        d=-r*((M(r+h,z)[0]/(r+h)-M(r-h,z)[0]/(r-h))+(M(r,z+h)[1]-M(r,z-h)[1])/r)/(2*h);x,y=(r*r+z*z,z*z/(r*r+z*z)) if ball else (r*r,(2*z/H)**2)
        ev=lambda p:mp.fsum(mp.mpf(v.numerator)/v.denominator*x**k[0]*y**k[1] for k,v in p.items())
        worst=max(worst,abs(ev(cd[0][0][0])/wA(x,y)-(d-m[0]**2-m[1]**2)),abs(ev(cd[1][0][0])/wB(x,y)-(d-mp.mpf(str(L))**2)))
    return float(worst)
if __name__=='__main__':
    for f in sys.argv[1:]:
        t=time.time();j=json.load(open(f));L=j['Lambda'];c=j['c'];e=formula_test(j,c,L);ok,n,why=prove(j,c,L)
        print('%s %s H %g: Lambda %s %s (%d cells) %s; polynomials against the definition: difference %.0e'%(f.split('/')[-1],j['kind'],j['H'],L,'PROVED' if ok else 'NOT PROVED',n,why,e),flush=True)
        print('  controls, each must be False: field doubled',prove(j,[[[2*v for v in r] for r in k] for k in c],L)[0],'| value +2 per cent',prove(j,c,round(1.02*L,3))[0],flush=True)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
