#!/usr/bin/env python3
"""critical masses mu_c(a), l=m=1: at w = Om exactly the problem is real; both programs prove a change of sign on [mu-1e-28,mu+1e-28];
program W proves that the radial function has no zero outside the horizon."""
import sys, fraction as F, wronskian as W
from flint import arb, acb, ctx
F.setP(200); ctx.dps=60; bad=0; n=0
for a in ('0.3','0.5','0.6','0.7','0.8','0.9','0.95','0.99'):
    fa=float(a); fb=(1-fa*fa)**.5; o=fa/(2*(1+fb)); x=o*o; mu0=o*(1-4.22296*x+3.47889*x*x)/(1-4.34825*x+3.85449*x*x); k=(mu0**2-o*o)**.5      # start value: published fit
    N=int((85/(4*(4*k*fb)**.5))**2); b=F.bof(a); O=F.half(F.csqrt(F.div(F.sub(F.it(1),b),F.add(F.it(1),b)))); f=lambda u:F.F(b,u,O,1,N); c=lambda z:(z[0],0,0)
    x0,x1=F.fr('%.15f'%mu0),F.fr('%.15f'%(mu0+1e-7*mu0)); f0,f1=f(c(x0)),f(c(x1))
    for _ in range(20):
        x2=c(F.sub(x1,F.mul(F.div(c(f1),c(F.sub(f1,f0))),F.sub(x1,x0)))); x0,f0,x1=x1,f1,x2
        if abs(x1[0]-x0[0])<F.ONE//10**33: break
        f1=f(c(x1))
    e=F.ONE//10**28; p,q=f((x1[0]+e,0,0)),f((x1[0]-e,0,0)); f((x1[0],0,e+1)); okF=(p[0]>p[2] and q[0]<-q[2]) or (p[0]<-p[2] and q[0]>q[2])     # third call: no pole in between
    ba=(1-arb(a)**2).sqrt(); Oa=arb(a)/(2*(1+ba)); u=arb(x1[0])/arb(F.ONE); g=W.grid(k,fb,36); d=arb(10)**-28; P,Q=[W.W(ba,u+t,Oa,1,g).real for t in (d,-d)]; okW=bool((P>0 and Q<0) or (P<0 and Q>0))
    nz=W.nodeless(ba,u+arb(0,d*2),Oa,1,g); good=okF and okW and nz; bad+=not good; n+=1
    print('a=%s Om=%s mu_c=%s ratio=%s W:%s F:%s no radial zero:%s'%(a,Oa.str(20,radius=False),u.str(28,radius=False),(u/Oa).str(12,radius=False),okW,okF,nz),flush=True)
print('RESULT clouds: %d critical masses within 1e-28, both programs %s'%(n,'FAIL' if bad else 'OK'))
