# Program A for the box certificate (rings, repulsion).  usage: region_a.py [controls]
# Input: boxes.json, a list of boxes [g, lam, kappa, dg, dlam, dkappa, y, -, h] with trial coefficients h (integers, units 2^-24) for the even
# subsets of {0..5} that contain 0.  Everything is evaluated in ball arithmetic (Arb); exp(D_0 h) is expanded as a product of cosh - sinh tau_A.
import json, os, sys, time
from fractions import Fraction as Fr
from flint import arb, fmpq, ctx
ctx.prec=80; R=5; CEN=R; UNIT=24
def A(x): x=Fr(x); return arb(fmpq(x.numerator,x.denominator))
REPS=[a for a in range(1,1<<(R+1)) if a&1 and bin(a).count('1')%2==0]
def rep(m):
    while m and not m&1: m>>=1
    return m
REP=[rep(m) for m in range(1<<(2*R+1))]
def coeff(h):                                       # Walsh coefficients of exp(D_0 h), D_0 h = -2 sum of h_A tau_A over the A that contain the centre
    c={0:arb(1)}
    for a,v in zip(REPS,h):
        if v==0: continue
        x=arb(fmpq(2*v,1<<UNIT)); ch,sh=x.cosh(),x.sinh()
        for i in range(R+1):
            if a>>i&1:
                m=a<<(CEN-i); d={}
                for k,z in c.items(): d[k]=d.get(k,0)+ch*z; d[k^m]=d.get(k^m,0)-sh*z
                c=d
    return c
def check(b):                                       # condition (box) of the paper; returns the certified gap or None
    g,l,k,dg,dl,dk,y,_,h=b; cb=coeff(h); s=(1<<(CEN-1))|(1<<(CEN+1)); kk=A(k); c={}
    for m,z in cb.items():
        c[m]=c.get(m,0)+z
        if k: c[m^s]=c.get(m^s,0)-kk*z
    r=c[0]; q=sum((abs(z) for m,z in c.items() if m),arb(0)); cl={3:A(g),5:-A(l)}
    for m,z in c.items():
        if m: cl[REP[m]]=cl.get(REP[m],0)+z
    e=A(dk)*sum((abs(z) for z in cb.values()),arb(0)); W=sum((abs(z) for z in cl.values()),arb(0))+A(dg)+A(dl)+e
    Y=A(y); N=Y.exp()-1; a=r-q-e; B=r+q+e
    return float((2*(a-B*N)).lower()) if bool(Y>0) and bool(Y*a>=W+B*(N-Y)) and bool(a-B*N>0) else None
def covered(boxes,lo,hi,meets,depth=0):             # exact bisection: every cell that meets the region lies in one box
    if not meets(lo,hi): return True
    near=[b for b in boxes if all(b[0][i]<=hi[i] and lo[i]<=b[1][i] for i in range(3))]
    if any(all(b[0][i]<=lo[i] and hi[i]<=b[1][i] for i in range(3)) for b in near): return True
    if depth>13 or not near: return False
    parts=[(lo,hi)]
    for i in range(3):
        if hi[i]>lo[i]:
            mid=(lo[i]+hi[i])/2; parts=[p for (u,v) in parts for p in ((u,v[:i]+(mid,)+v[i+1:]),(u[:i]+(mid,)+u[i+1:],v))]
    return all(covered(near,u,v,meets,depth+1) for u,v in parts)
ends=lambda bs: [(tuple(Fr(b[i])-Fr(b[i+3]) for i in range(3)),tuple(Fr(b[i])+Fr(b[i+3]) for i in range(3))) for b in bs]
REG={'B1':((Fr(0),)*3,(Fr(1),Fr(5,32),Fr(0)),lambda lo,hi: lo[0]<Fr(54,100)+Fr(18,10)*hi[1]),
     'B2':((Fr(0),Fr(0),Fr(-1,32)),(Fr(1,2),Fr(1,8),Fr(1,32)),lambda lo,hi: True)}
if __name__=='__main__':
    t=time.time(); D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'boxes.json'))); good=True
    if 'controls' in sys.argv:
        b=max(D['B1'],key=lambda b:b[0]); wide=list(b); wide[3]=4*b[3]; att=list(b); att[1]=-b[1]
        for name,x in (('box with four times its width in g',wide),('sign of the interaction reversed, same trial function',att)):
            z=check(x); print('control, %s: %s'%(name,'REFUSED, condition (box) fails' if z is None else 'accepted, gap %.4f'%z)); good&=z is None
        z=check(b); print('the box itself: gap %.5f'%z if z else 'the box itself fails'); good&=z is not None
        z=covered(ends([x for x in D['B1'] if x is not b]),*REG['B1']); print('control, one box removed: area covered',z); good&=not z
    else:
        for k,name in (('B1','kappa=0, 0<=lam<=5/32, 0<=g<=0.54+1.8 lam'),('B2','|kappa|<=1/32, 0<=lam<=1/8, 0<=g<=1/2')):
            z=[check(b) for b in D[k]]; ok=None not in z; cv=covered(ends(D[k]),*REG[k]); good&=ok and cv
            sub=[x for x,b in zip(z,D[k]) if b[0]-b[3]<.25 and b[1]-b[4]<.125]
            print('%s: %s, %d boxes, all conditions hold %s, area covered %s, smallest gap %.5f; on g<=1/4, lam<=1/8: %.5f  (%.0f s)'%(k,name,len(z),ok,cv,min(z) if ok else 0,min(sub) if ok else 0,time.time()-t),flush=True)
    print('RESULT region_a%s %s'%(' controls' if 'controls' in sys.argv else '','OK' if good else 'FAIL')); sys.exit(not good)
