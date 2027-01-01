#!/usr/bin/env python3
"""C from program 1 (line integrals) against program 2 (histogram, kT/t = .002 to .004)."""
import sys; sys.path.insert(0,__file__.rsplit("/",1)[0] if "/" in __file__ else ".")
import contour as c, grid as g
L=[("LSCO .26 a",(-.17,0.,0.),.74,.74),("LSCO .26 b",(-.12,.06,.07),.74,.74),("LSCO .26 c",(-.1364,.0682,.0651),.74,.74),("Nd-LSCO .24",(-.1364,.0682,.0651),.76,.76),("Bi2201 .40",(-.1/.36,.1,0.),.6,.6),("Bi2201 .40, second",(-.1/.37,.036/.37,0.),.6,.6),("Bi2201 .40, third",(-.1364,.0682,0.),.6,.6)]+[("electron-doped %.2f"%r,(-r,r/2,0.),1.15,.85) for r in(.15,.25,.35,.45)]
bad=0
for nm,p,ne,n in L:
    b=[c.Band(*p)]; nz=8 if p[2] else 1; x=c.C_of(c.sheets(b,c.solve(b,ne,nz),nz),n); y=g.C(g.table(*p,M=1200 if p[2] else 2400),ne,n,.002 if p[2] else .004); ok=abs(x/y-1)<.01; bad+=not ok; print("%-20s %.3f %.3f %s"%(nm,x,y,"ok" if ok else "DIFFERENT"))
for t1,t2 in((-.3,.1),(-.3,.05),(-.3,0.),(-.25,.05),(-.25,0.),(-.2,.05)):
    b=[c.Band(t1,t2,0,.075),c.Band(t1,t2,0,-.075)]; x=c.C_of(c.sheets(b,c.solve(b,.77)),.77); P,Q=g.table(t1,t2,0,.075),g.table(t1,t2,0,-.075); y=g.C((P[0],)+tuple((P[j]+Q[j])/2 for j in(1,2,3)),.77,.77,.004); ok=abs(x/y-1)<.01; bad+=not ok; print("%-20s %.3f %.3f %s"%("Bi2212 %.2f %.2f"%(t1,t2),x,y,"ok" if ok else "DIFFERENT"))
x=c.C_of(c.sheets([c.Band(-.15,.075)],c.solve([c.Band(-.15,.075)],1.15)),1.15); print("control, electrons counted instead of holes: C = %.3f, below 1 as it must be"%x); assert x<1 and bad==0
print("BOTH PROGRAMS AGREE")
