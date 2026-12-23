"""Program A for the two radial discs: rigorous integration with Arb.  usage: python3 disc_a.py RESULTDIR"""
import json,os,sys
HERE=os.path.dirname(os.path.abspath(__file__)); good=True
from flint import acb,arb,ctx
ctx.prec=100
for o in json.load(open(HERE+'/trials.json'))['disc']:
    a=[acb(x)/10**7 for x in o['a']]; pi=acb.pi(); K=len(a)
    def tg(t):
        P=sum((a[k]*t**k for k in range(K)),acb(0)); return pi-(1-t)*P           # (pi-theta)/t
    def dth(t):  # theta'
        return -pi+sum((a[k]*((k+1)*t**k-(k+2)*t**(k+1)) for k in range(K)),acb(0))
    sinc=lambda x:x.sinc()
    I=lambda F:(acb.integral(lambda t,_:F(t),0,1)).real*2*arb.pi()
    A=I(lambda t:dth(t)**2*t/2+t*(tg(t)*sinc(t*tg(t)))**2/2)
    B=-I(lambda t:dth(t)*t-(t*tg(t)).sin()*(t*tg(t)).cos()); C=I(lambda t:(1+(t*tg(t)).cos())*t)
    v=C*arb(o['h'])-B*B/(4*A); good=good and bool(v<0)
    print('h=%s A0=%s B0=%s C0=%s h*C0-B0^2/(4 A0)=%s'%(o['h'],A.str(12),B.str(12),C.str(12),v.str(8)),'negative' if v<0 else 'NOT NEGATIVE')
    if len(sys.argv)>1: json.dump(dict(h=o['h'],A=float(A.upper())*(1+1e-14),B=float(B.lower())*(1-1e-14),C=float(C.upper())*(1+1e-14)),open(sys.argv[1]+'/disc_a_%s.json'%o['h'],'w'))
print('RESULT disc_a','OK' if good else 'FAIL')
