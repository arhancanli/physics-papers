#!/usr/bin/env python3
# Certified times from the CELL lines of region.py. Checks with exact fractions that the cells cover the region. Nothing is imported from region.py.
# usage: evaluate.py q0 q1 k0 k1 [ka kb] -- LOG...     with ka kb: only the cells that meet ka q^2<=a_z<=kb q^2 are used for the times
# Starts: "energy r": H2 <= (3/2) a_z r^2;  "displacement s": distance vector at rest, off the crystal by s (unit d) in any direction, at any rf phase: H2 <= cu s^2.
# T >= (1-k1) sum_i int dE / ( R(E_{i+1}) (E/E_{i+1})^{(n+1)/2} ) from E0' = E0 (1+k0)/(1-k1) to E1; k0=kap at the next listed energy above E0; output in rf periods (t/pi)
import sys, math, gzip
from fractions import Fraction as Fr
def load(files):   # list of (cell, degree, cu, cv, rows), number of BAD lines
    D=[]; bad=0
    for fn in files:
        for l in (gzip.open(fn,"rt") if fn.endswith(".gz") else open(fn)):
            v=l.split()
            if v and v[0]=="BAD": bad+=1
            if not v or v[0]!="CELL": continue
            c=tuple(map(Fr,v[1:5])); assert v[5]=="n" and v[7]=="cu" and v[9]=="cv"
            D.append((c,int(v[6]),float(v[8]),float(v[10]),[tuple(map(float,x.split())) for x in l.split("|")[1:]]))
    return D,bad
def cover(D,ql,qh,kl,kh):
    Q=sorted({c[0][:2] for c in D}); x=ql; ok=True
    for q0,q1 in Q:
        ok&=q0<=x; x=max(x,q1); y=kl*q0*q0
        for a0,a1 in sorted(c[0][2:] for c in D if c[0][:2]==(q0,q1)):
            ok&=a0<=y; y=max(y,a1)
        ok&=y>=kh*q1*q1
    return ok and x>=qh
def time(n,rows,E0):   # best (time, bound of |u|)
    E=[r[0] for r in rows]; i0=0
    while E[i0]<E0: i0+=1        # E[i0] >= E0
    if i0==0 and E0<E[0]*(1-1e-9): pass     # energies below the list: the first interval is extended downwards (R(E)/E^{(n+1)/2} does not decrease)
    k0=rows[i0][2]; best=(0.,0.); p=(n+1)/2.
    for j in range(max(i0,1),len(rows)):
        k1=rows[j][2]
        if k1>=.5: break
        lo=E0*(1+k0)/(1-k1)*(1+1e-12); s=0.
        for i in range(max(i0-1,0),j):
            a,b=max(lo,E[i]) if i>0 else lo,E[i+1]
            if a<b: s+=b/rows[i+1][3]*((b/a)**(p-1)-1)/(p-1)
        s*=(1-k1)*(1-1e-9)/math.pi
        if s>best[0]*1.05: best=(s,rows[j][1])
    return best
def main():
    i=sys.argv.index("--"); g=list(map(Fr,sys.argv[1:i])); ql,qh,kl,kh=g[:4]; ka,kb=g[4:6] if len(g)>4 else (kl,kh); D,bad=load(sys.argv[i+1:])
    ok=cover(D,ql,qh,kl,kh) and bad==0; C=[c for c in D if c[0][2]<=kb*c[0][1]**2 and c[0][3]>=ka*c[0][0]**2]
    n=C[0][1]; print("degree",n,"cells",len(D),"used",len(C),"bad",bad,"cover","COMPLETE" if ok else "NOT COMPLETE",
      "| H2 <= (%.4f q |u| + %.4f |u'|)^2 | size of a displacement 0.01 at rest <= %.4f | displacement of size 0.01 >= %.5f"%(max(math.sqrt(c[2])/float(c[0][0]) for c in C),max(math.sqrt(c[3]) for c in C),max(.01*math.sqrt(c[2]/(1.5*float(c[0][2]))) for c in C),min(.01*math.sqrt(1.5*float(c[0][2])/c[2]) for c in C)))
    for kind,L in (("energy",(.01,.02,.03,.05)),("displacement",(.001,.003,.005,.01,.02))):
        for r in L:
            res=[time(c[1],c[4],(1.5*float(c[0][3])*r*r if kind=="energy" else c[2]*r*r)*(1+1e-12))+(c[0],) for c in C]; w=min(res)
            print("%-12s %.3f  N >= %.4g  |u| <= %.4f  worst cell q=%.4f kappa=%.4f"%(kind,r,w[0]*(1-1e-4),max(x[1] for x in res)*(1+1e-4),float(w[2][1]),float(w[2][3]/w[2][1]**2)))
    print("RESULT evaluate","OK" if ok else "FAIL")
if __name__=="__main__": main()
