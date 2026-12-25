#!/usr/bin/env python3
"""Compares the logs of nopair_sum.py and green_functions.py (floating point; NOT part of the proof).
1. Where both programs have treated the same LAM and alpha, the two values of T=(dE_2s-dE_2p)/al^5 must agree to 2e-5.
2. The remainder T-(1/(6 pi))log(LAM/al^2) must stay bounded; a fit s*log(1/al)+c+a*al*log(1/al)+b*al with free slope s is compared with 1/(3 pi).
Reads logs/*.log and logs/long/*.log."""
import glob,re,math,sys
import numpy as np
def read(pat):
    d={}
    for f in sorted(glob.glob("logs/"+pat+"*.log")+glob.glob("logs/long/"+pat+"*.log")):
        for m in re.finditer(r"VALUE al(?:pha)? ([\d.]+) Lam ([\d.]+) .*? T ([-\d.]+) remainder ([-\d.]+)",open(f).read()):
            d[(float(m[2]),round(float(m[1]),4))]=(float(m[1]),float(m[3]),float(m[4]))
    return d
A,B=read("nopair_sum"),read("green_functions"); common=sorted(set(A)&set(B)); bad=0
print("  LAM   alpha   log(1/al)   T (sum over states)   T (Green functions)   remainder")
for k in sorted(set(A)|set(B),key=lambda x:(x[0],-x[1])):
    a,b=A.get(k),B.get(k); r=(b or a)[2]
    print("%5.2f %8.5f %8.4f %18s %21s %14.6f"%(k[0],(b or a)[0],-math.log((b or a)[0]),"%.5f"%a[1] if a else "-","%.6f"%b[1] if b else "-",r))
diff=max(abs(A[k][1]-B[k][1]) for k in common) if common else 1; bad+=diff>2e-5 or len(common)<2
print("common points %d, largest difference of T %.1e"%(len(common),diff)); bad+=max(abs(v[2]) for v in list(A.values())+list(B.values()))>0.2
for lam in sorted({k[0] for k in B}):
    v=sorted(x for k,x in B.items() if k[0]==lam and x[0]<0.15)
    if len(v)<5: continue
    al=np.array([x[0] for x in v]); l=-np.log(al); c=np.linalg.lstsq(np.stack([l,1+0*l,al*l,al],1),np.array([x[1] for x in v]),rcond=None)[0]
    print("LAM %.2f, %d points with alpha<0.15: free slope %.4f, 1/(3 pi)=%.4f"%(lam,len(v),c[0],1/3/math.pi)); bad+=abs(c[0]-1/3/math.pi)>5e-3
print("RESULT "+("ok" if not bad else "fail"))
