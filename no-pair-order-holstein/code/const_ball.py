# Constants of Theorem A, program 1: ball arithmetic (Arb). Units kappa = 1, U = k, tau^2 = 1/(2d), e^m = 1.001; Omega/T <= 1/C.
# Ordinary floating point only proposes u0, g, eps. The four conditions of Section 10.4 are then proved with balls.
# Writes the parameters to const_params.txt (read by const_decimal.py).
# With the argument --control: C = 250 for d = 2, U = 3 kappa must NOT be provable (exit code 1).
import math, os, sys
from flint import arb, ctx
ctx.prec=120
def quantities(d,k,C,u,g,e,F):
    if F is arb: sq=lambda x:x.sqrt(); ex=lambda x:x.exp(); lg=lambda x:x.log(); pi=arb.pi()
    else: sq,ex,lg,pi=math.sqrt,math.exp,math.log,math.pi
    one=F(1); t2=one/(2*d); tau=sq(t2); th=one/C; D=g-1
    q4=sq(sq(one+k/(4*u)))                        # e^{eta/4}
    coth=(q4+1/q4)/(q4-1/q4)
    c1=4*u*th*th*(39+d*lg(coth))                  # (1) must be <= 1
    dp=sq(D*D+t2)-D+2*e*t2/((D-e)*(D-e))
    br=one/2+g*g/(2*k*k)-sq(g*g+t2)/k-dp/k-th*th/24
    A=e/(k*th); B=sq(pi/2); x=sq(u); z=A*x-B      # z > 0
    c2=(tau+dp)/k+th*th/12
    c3=3*A*A*(1-B/(A*x))-c2-1/u                   # (3) must be >= 0
    em=one+one/1000; w=4*(u/k)*em/(1-em/(g-e))
    a1,a2=-u*br,u*c2-3*z*z
    if F is float and (a1>600 or a2>600 or z<=0 or g-e<=em): return c1,-9.,-9.,9e9,z
    tot=ex(one)*w*(16*(g/k)*sq(u/(2*pi))*ex(a1)+4*sq(F(2))*ex(a2))   # (4) must be < 1
    return c1,u*br,c3,tot,z                       # (2) is u*br >= 3/2
TAB=[(2,'2.8',1200),(2,'3',330),(2,'3.25',216),(2,'3.5',172),(2,'4',134),(2,'5',100),(2,'6',84),(2,'8',69),
     (3,'2.5',1200),(3,'2.75',315),(3,'3',212),(3,'3.5',150),(3,'4',123),(3,'5',97),(3,'6',83),(3,'8',69)]
control='--control' in sys.argv
if control: TAB=[(2,'3',250)]
allok=True; lines=[]
for d,ks,C in TAB:
    k=float(ks); lo,hi=1.,1e6
    for _ in range(100):
        m=(lo+hi)/2
        if quantities(d,k,C,m,1.4,.01,float)[0]<.9998: lo=m
        else: hi=m
    u=math.floor(lo*100)/100; best=(9e9,1.4,.01)
    for j in range(4,200):
        g=round(1+j*(min(k,4)-1)/400,3)
        for e in (.002,.003,.004,.005,.006,.008,.01,.013,.016,.02,.025,.03,.04,.05,.06,.08,.1):
            if e<.6*(g-1):
                r=quantities(d,k,C,u,g,e,float)
                if r[1]>1.5 and r[2]>0 and g*g+1/(2*d)<k*k: best=min(best,(r[3],g,e))
    _,g,e=best; ga,ea=arb(str(g)),arb(str(e)); r=quantities(d,arb(ks),arb(C),arb(str(u)),ga,ea,arb)
    ok=bool(r[0]<1) and bool(r[1]>1.5) and bool(r[2]>0) and bool(r[3]<1) and bool(r[4]>0) and bool(ga*ga+arb(1)/(2*d)<arb(ks)**2) and bool(ga-ea>arb('1.001')); allok&=ok
    lines.append('%d %s %d %s %s %s\n'%(d,ks,C,u,g,e))
    print('d=%d U=%s kappa C=%d: u0=%s g=%s eps=%s | (1) %.4f (2) %.2f (3) %.3f (4) %.4f %s'%(d,ks,C,u,g,e,*[float(x.mid()) for x in r[:4]],'proved' if ok else 'NOT PROVED'))
if control: print('CONTROL','not provable, as it must be' if not allok else 'PROVED: SOMETHING IS WRONG'); sys.exit(0 if allok else 1)
open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'const_params.txt'),'w').writelines(lines)
print('RESULT const_ball:','ALL ROWS PROVED' if allok else 'FAILED')
