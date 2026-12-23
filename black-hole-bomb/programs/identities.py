"""Exact proof of the algebraic identities of the paper (integer polynomials in several variables, python-flint; no random points):
radial equation, three-term recurrence, tail polynomial."""
OK=[]; _p=print
def print(*a): OK.extend(x for x in a if isinstance(x,bool)); _p(*a)
from flint import fmpz_mpoly_ctx, Ordering
cx=fmpz_mpoly_ctx.get(['b','w','k','m','L','x','a','i','n'],Ordering.lex); gb,gw,gk,gm,gL,gx,ga_,gi,gn=cx.gens(); one=gb*0+1
def red(p):   # i^2=-1, a^2=1-b^2
    out=gb*0
    for e,c in p.to_dict().items():
        e=[int(v) for v in e]; t=one*int(c)
        for g,q in zip((gb,gw,gk,gm,gL,gx,None,None,gn),e):
            if g is not None and q: t=t*g**q
        ea,ei=e[6],e[7]
        if ea%2: t=t*ga_
        t=t*(1-gb*gb)**(ea//2)
        if ei%4 in(2,3): t=-t
        if ei%2: t=t*gi
        out=out+t
    return out
class Q:
    def __init__(s,n,d=None): s.n=n*one if isinstance(n,int) else n; s.d=one if d is None else d
    def c(o): return o if isinstance(o,Q) else Q(o)
    def __add__(s,o): o=Q.c(o); return Q(red(s.n*o.d+o.n*s.d),s.d*o.d) if s.d!=o.d else Q(red(s.n+o.n),s.d)
    __radd__=__add__
    def __neg__(s): return Q(-s.n,s.d)
    def __sub__(s,o): return s+(-Q.c(o))
    def __rsub__(s,o): return Q.c(o)-s
    def __mul__(s,o): o=Q.c(o); return Q(red(s.n*o.n),s.d*o.d)
    __rmul__=__mul__
    def __truediv__(s,o): o=Q.c(o); return Q(red(s.n*o.d),s.d*o.n)   # denominators here never contain i or a
    def zero(s): return red(s.n)==gb*0
b,w,k,m,L,x,a,I,n=[Q(g) for g in cx.gens()]; rp,rm=1+b,1-b
def sq(z): return z*z
def Uof(r,D,mu2): return sq(w*(r*r+a*a))-4*a*m*w*r+a*a*m*m-D*(mu2*r*r+a*a*w*w+L)
mu2=w*w+k*k
r=x; D=r*r-2*r+a*a; K=(r*r+a*a)*w-a*m
print('U = K^2-D(mu^2r^2+Lam+a^2w^2-2amw):',(K*K-D*(mu2*r*r+L+a*a*w*w-2*a*m*w)-Uof(r,D,mu2)).zero())
omx=1-x; r=(rp-rm*x)/omx; y1=2*b*x/omx; y2=2*b/omx
print('r-r+, r-r-:',(r-rp-y1).zero(),(r-rm-y2).zero())
D=y1*y2; Dp=2*r-2; U=Uof(r,D,mu2); sg=(2*rp*w-a*m)/(2*b); chi=(2*w*w-mu2)/k
iy1=omx/(2*b*x); iy2=omx/(2*b); e2=I*sg+chi-1
Lg=-(I*sg)*iy1+e2*iy2-k; Lp=I*sg*iy1*iy1-e2*iy2*iy2; X1=2*b*iy2*iy2; X2=-2*X1*iy2
k2=D*D*X1*X1; k1=D*D*(X2+2*Lg*X1)+D*Dp*X1; k0=D*D*(Lg*Lg+Lp)+D*Dp*Lg+U
ph=(2*w-a*m)/b; is2=2*I*sg; V=chi+2*I*w; u=w+I*k
c3=2*b*u*u-2*I*u*V+k*k*a*a-2*I*m*k*a-L-1+V-2*k*b+I*ph*(1-V)
b1=2*is2-2+2*chi-4*k*b
al=lambda n:(n+1)*(n+1-is2); be=lambda n:-2*n*n+n*b1+c3; ga=lambda n:(n-V)*(n-chi-I*ph)
c0=1-is2; c1=b1-2; c2=3-V-chi-I*ph; c4=V*(chi+I*ph); c5=c2+c4-2
# ODE x(1-x)^2 f''+(c0+c1x+c2x^2)f'+(c3+c5x)f=0 <-> al a_{n+1}+be a_n+ga a_{n-1}=0
print('al,be,ga from ODE:',(al(n)-(n*(n+1)+c0*(n+1))).zero(),(be(n)-(-2*n*(n-1)+c1*n+c3)).zero(),(ga(n)-((n-1)*(n-2)+c2*(n-1)+c5)).zero())
p2,p1,p0=x*omx*omx,c0+c1*x+c2*x*x,c3+c5*x
print('k1p2=p1k2:',(k1*p2-p1*k2).zero(),' k0p2=p0k2:',(k0*p2-p0*k2).zero())
B1=b1-4;B0=b1-2+c3;A1=2-is2;G1=2-(V+chi+I*ph);G0=(1-V)*(1-chi-I*ph)
T=16*k*b*n*n*n+(-2*(B0+c3)+b1*B1-4*(G0+c0+A1*G1))*n*n+(b1*B0+c3*B1-4*(A1*G0+c0*G1))*n+c3*B0-4*c0*G0
print('be_n be_{n+1}-4 al_n ga_{n+1} = 16kb n^3+e2 n^2+e1 n+e0:',(be(n)*be(n+1)-4*al(n)*ga(n+1)-T).zero())
# program O: S D^2 r^2 = sum_j s_j r^(j+2) with v0=-k+c/r, c=nu-1, nu k=w^2-k^2; and the quartic U/(4b^2) in zeta=(r-r+)/(2b)
r=x; D=r*r-2*r+a*a; c=(w*w-k*k)/k-1; d=4+2*a*a; e=c*c-c; LL=a*a*w*w+L
S=[a*a*a*a*e,-2*a*a*a*a*k*c-4*a*a*e-2*a*a*c,a*a*a*a*w*w+a*a*m*m-a*a*LL+a*a*a*a*k*k+8*a*a*k*c+d*e+2*a*a*k+d*c,2*LL-4*a*m*w-4*a*a*k*k-2*k*c*d-4*e-k*d-6*c,a*a*k*k-L+4*k*k+8*k*c+c*c+c+6*k]
lhs=r*r*Uof(r,D,mu2)+D*D*(sq(c-k*r)-c)+D*(2*r-2)*(c-k*r)*r
print('S:',(lhs-(S[0]+S[1]*r+S[2]*r*r+S[3]*r*r*r+S[4]*r*r*r*r)).zero())
z=x; r=rp+2*b*z; D=4*b*b*z*(z+1); s_=(2*rp*w-a*m)/(2*b)
print('U/(4b^2):',(Uof(r,D,mu2)/(4*b*b)-(sq(s_+2*rp*w*z+2*b*w*z*z)-z*(z+1)*(mu2*r*r+L+a*a*w*w-2*a*m*w))).zero())
_p('RESULT identities: %d of %d hold %s'%(sum(OK),len(OK),'OK' if len(OK)==11 and all(OK) else 'FAIL'))
