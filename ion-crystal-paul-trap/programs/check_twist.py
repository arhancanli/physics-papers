#!/usr/bin/env python3
# Reads BLOCK lines of twist_region.py: exact cover of the region by blocks (each block is split only by bisection inside the program), number of boxes, worst values.
# usage: check_twist.py q_lo q_hi kap_lo kap_hi dmax LOG...
import sys
from fractions import Fraction as Fr
ql,qh,kl,kh,dm=map(Fr,sys.argv[1:6]); D={}; n=0; det=-9.; res=9.; fail=0
for fn in sys.argv[6:]:
    for l in open(fn):
        v=l.split()
        if v and v[0]=="FAIL": fail+=1
        if not v or v[0]!="BLOCK": continue
        c=tuple(map(Fr,v[1:7])); assert c[4]==0 and c[5]>=dm*c[1]**2; D.setdefault(c[:2],[]).append(c[2:4]); n+=int(v[8]); det=max(det,float(v[10])); res=min(res,float(v[12]))
x=ql; ok=fail==0
for q in sorted(D):
    ok&=q[0]<=x; x=max(x,q[1]); y=kl*q[0]**2
    for a in sorted(D[q]): ok&=a[0]<=y; y=max(y,a[1])
    ok&=y>=kh*q[1]**2
ok&=x>=qh and det<0 and res>0
print("blocks",sum(map(len,D.values())),"boxes",n,"det T' <= %g"%det,"resonance distance >= %g"%res,"RESULT check_twist","OK" if ok else "FAIL")
