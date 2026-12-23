"""Certified enclosures (Arb) of the maximal speed and of the root-mean-square speed of the flow, and of the critical value in these units."""
from flint import arb,acb,ctx
import heapq
ctx.prec=80
E=arb(14)/100; pi=arb.pi()
def coef(r):          # |u|^2 = a (3X-1)^2 + b X(1-X),  X = cos^2(theta)
    s,c=(pi*r).sin(),(pi*r).cos(); q=2*s+pi*r*c; return 9*E*E*s*s, 9*(E*E*q*q+r*r*s*s)
def dcoef(r):
    s,c=(pi*r).sin(),(pi*r).cos(); q=2*s+pi*r*c; dq=3*pi*c-pi*pi*r*s; return 18*E*E*s*c*pi, 18*(E*E*q*dq+r*s*s+r*r*s*c*pi)
F=lambda a,b,X:a*(3*X-1)**2+b*X*(1-X)
def upper(r0,r1,x0,x1):       # first-order form about the centre of the box
    rm,xm=arb((r0+r1)/2),arb((x0+x1)/2); R,X=arb(r0).union(arb(r1)),arb(x0).union(arb(x1)); a,b=coef(R); da,db=dcoef(R)
    v=F(*coef(rm),xm)+F(da,db,X)*(R-rm)+(6*a*(3*X-1)+b*(1-2*X))*(X-xm); return float(v.upper())
def maximum(tol=1e-7):
    low=0.; h=[(-9.,0.,1.,0.,1.)]; n=0
    while True:
        u,r0,r1,x0,x1=heapq.heappop(h); n+=1
        v=F(*coef(arb((r0+r1)/2)),arb((x0+x1)/2)); low=max(low,float(v.lower()))
        if -u-low<tol: return low,-u,n
        if r1-r0>=x1-x0: q=[(r0,(r0+r1)/2,x0,x1),((r0+r1)/2,r1,x0,x1)]
        else: q=[(r0,r1,x0,(x0+x1)/2),(r0,r1,(x0+x1)/2,x1)]
        for b in q: heapq.heappush(h,(-upper(*b),*b))
l,u,n=maximum(); lo,hi=arb(l).sqrt(),arb(u).sqrt(); m=lo.union(hi); print('maximal speed',m,'boxes',n)
I=lambda f:acb.integral(lambda z,_:f(z),0,1).real; s=lambda z:(pi*z).sin(); q=lambda z:2*s(z)+pi*z*(pi*z).cos()
rms=(arb(3)*(36*E*E*I(lambda z:s(z)**2*z*z)+6*(E*E*I(lambda z:q(z)**2*z*z)+I(lambda z:s(z)**2*z**4)))/5).sqrt(); print('root-mean-square speed',rms)
A,B=arb('53.55859375'),arb('53.56640625'); print('critical value lies between %s and %s (maximal speed as unit)'%((A*m).lower().str(8,radius=False),(B*m).upper().str(8,radius=False)))
print('                 and between %s and %s (rms speed as unit)'%((A*rms).lower().str(8,radius=False),(B*rms).upper().str(8,radius=False)))
ok=m>arb('0.94022') and m<arb('0.94023') and A*m>arb('50.35') and B*m<arb('50.37'); print('RESULT speed','OK' if ok else 'FAILED')
