"""Interval arithmetic for the numbers of the paper (mpmath.iv). 'control' asks for slightly better numbers and must be refused."""
import sys
from mpmath import iv, mp
iv.dps=30; c=len(sys.argv)>1 and sys.argv[1]=="control"; ok=True
def need(text,cond):
    global ok
    cond=bool(cond); ok&=cond; print(("yes " if cond else "NO  ")+text)
one=iv.mpf(1); pi=iv.pi; K=iv.mpf(48)
cosh=lambda x:(iv.exp(x)+iv.exp(-x))/2
s=2/iv.sqrt(K); EW4=24/s**4*iv.exp(K*(cosh(s)-1))
need("E W^4 <= 27772",EW4.b<=27772)
need("phi_0 = 1/%d: phi_0^2 <= 6 (1/7)/E W^4"%(175 if c else 181),(one/(175 if c else 181)**2).b<=(6*one/7/27772).a)
need("(1/96)(1/7) = 1/672 and (1/96)(1/28) = 1/2688",96*7==672 and 96*28==2688)
need("3/(384 pi) > 1/%d"%(400 if c else 403),(3/(384*pi)).a>(one/(400 if c else 403)).b)
need("log(7/5) > 0.336",iv.log(7*one/5).a>0.336)
u=iv.log(400*one/48+iv.sqrt((400*one/48)**2+1)); tail=iv.log(2)+48*(cosh(u)-1)-400*u; eK=-72*pi**2
need("log P(|W|>400) <= -771 <= log(e_K/2)",tail.b<=-771 and -771<=(eK-iv.log(2)).a)
need("2 pi/1200 <= 1/181",(2*pi/1200).b<=(one/181).a)
need("log[(e_K/2) 8/1800^2] >= -725 + log 2",(eK-iv.log(2)+iv.log(8*one/1800**2)).a>=(-725+iv.log(2)).b)
need("c = exp(-%d): -725 - log 96 >= -%d"%((728,728) if c else (730,730)),(-725-iv.log(96*one)).a>=(-728 if c else -730))
need("s/2 = 0.65 <= log 2",iv.mpf("0.65").b<=iv.log(2).a)
print("RESULT","OK" if ok else "FAIL"); sys.exit(not ok)
