# Constants of Theorem A, program 2: the same four conditions, written separately from the text, only the standard library:
# decimal arithmetic with 60 digits, every quantity is a pair (lower, upper), widened after every operation.
# Reads the parameters u0, g, eps from const_params.txt; they are only witnesses. Units kappa = 1.
from decimal import Decimal as X, getcontext
import os
getcontext().prec=60; EPS=X(10)**-50
class I:
    def __init__(s,a,b=None): s.a=X(a); s.b=X(a) if b is None else X(b)
    @staticmethod
    def mk(v): lo,hi=min(v),max(v); return I(lo-abs(lo)*EPS,hi+abs(hi)*EPS)
    def __add__(s,o): o=o if isinstance(o,I) else I(o); return I.mk([s.a+o.a,s.b+o.b])
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): o=o if isinstance(o,I) else I(o); return s+(-o)
    def __mul__(s,o): o=o if isinstance(o,I) else I(o); return I.mk([p*q for p in (s.a,s.b) for q in (o.a,o.b)])
    def inv(s): assert s.a>0 or s.b<0; return I.mk([1/s.a,1/s.b])
    def __truediv__(s,o): o=o if isinstance(o,I) else I(o); return s*o.inv()
    def root(s): return I.mk([s.a.sqrt(),s.b.sqrt()])
    def exp(s): return I.mk([s.a.exp(),s.b.exp()])
    def ln(s): return I.mk([s.a.ln(),s.b.ln()])
PI=I('3.14159265358979323846264338327950288','3.14159265358979323846264338327950289'); ONE=I(1)
ok=True; rows=0
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'const_params.txt')):
    f=line.split(); d=int(f[0]); U,C,u,g,eps=map(I,f[1:]); theta=ONE/C; rows+=1
    tau2=ONE/I(2*d); tau=tau2.root(); D=g-ONE; T=U/u
    eta=(ONE+T/I(4)).ln(); h=eta/I(4); M=(((h.exp()+(-h).exp())/(h.exp()-(-h).exp())).ln()*I(d)).exp()
    one=I(4)*u*theta*theta*(I(39)+M.ln())
    delta=(D*D+tau2).root()-D; deltap=delta+I(2)*eps*tau2/((D-eps)*(D-eps)); gam=g/U
    bracket=I('0.5')+gam*gam/I(2)-(gam*gam+tau2/(U*U)).root()-deltap/U-theta*theta/I(24)
    s=(PI/I(2)).root(); arg=eps*u.root()/(U*theta)-s
    grow=(tau+deltap)/U+theta*theta/I(12); A=eps/(U*theta)
    three=I(3)*A*A*(ONE-s/(A*u.root()))-grow-ONE/u
    q1=I(16)*gam*(u/(I(2)*PI)).root()*(-(u*bracket)).exp()
    q2=I(4)*I(2).root()*(u*grow-I(3)*arg*arg).exp()
    em=I('1.001'); beta=ONE/T; w=I(4)*beta*em/(ONE-em/(g-eps))
    four=ONE.exp()*(q1+q2)*w
    good=one.b<=1 and (u*bracket).a>=X('1.5') and three.a>=0 and arg.a>0 and four.b<1 and (g*g+tau2-U*U).b<=0 and (g-eps-em).a>0 and (D-eps).a>0
    ok&=good
    print('d=%d U=%s kappa: T >= %s Omega %s   (1) %.4f (2) %.2f (3) %.3f (4) %.4f'%(d,f[1],f[2],'proved' if good else 'NOT PROVED',one.b,(u*bracket).a,three.a,four.b))
print('RESULT const_decimal:','ALL ROWS PROVED' if ok and rows==16 else 'FAILED')
