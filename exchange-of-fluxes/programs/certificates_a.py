# polynomials, moments and trial vector (Sections 4.3 and 4.4), program A: exact integers and rationals; numpy only for integer matrix products
import json, os, sys, numpy as np
from fractions import Fraction as F
DATA=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),"data")
ok=True
def rep(t,v):
    global ok; ok&=bool(v); print(("ok   " if v else "FAIL ")+t)
# 1. polynomials: Sturm sequences. p(x^2)-x > 0 on [0,3], x-q(x^2) > 0 on [1,3]
D=json.load(open(DATA+"/polynomials.json")); p=[F(a,b) for a,b in D["p"]]; q=[F(a,b) for a,b in D["q"]]
def ev(c,x):
    s=F(0)
    for a in reversed(c): s=s*x+a
    return s
def trim(c):
    while c and c[-1]==0: c.pop()
    return c
def rem(a,b):
    a=a[:]
    while len(a)>=len(b):
        f=a[-1]/b[-1]; k=len(a)-len(b)
        for i,t in enumerate(b): a[i+k]-=f*t
        a.pop(); trim(a)
    return a
def sturm(c,lo,hi):
    ch=[c,trim([k*t for k,t in enumerate(c)][1:])]
    while True:
        r=rem(ch[-2],ch[-1])
        if not r: break
        ch.append([-t for t in r])
    def var(x): s=[v for v in (ev(c,x) for c in ch) if v!=0]; return sum(a*b<0 for a,b in zip(s,s[1:]))
    return var(lo)-var(hi)
def even(c): 
    o=[]
    for a in c: o+=[a,F(0)]
    return trim(o)
Pp=even(p); Pp[1]-=1; Qq=[-t for t in even(q)]; Qq[1]+=1
rep("p(x^2) > x on [0,3]", ev(Pp,F(0))>0 and sturm(Pp,F(0),F(3))==0)
rep("q(x^2) < x on [1,3]", ev(Qq,F(1))>0 and sturm(Qq,F(1),F(3))==0)
# 2. traces of (2A)^{2k} on a 16 x 16 torus, integers
L=16; n=2*L*L; AX=np.array([[-1,1],[-1,1]]); AY=np.array([[0,2],[0,0]]); Z=np.array([[0,2],[-2,0]])
def traces(flux):
    A=np.zeros((n,n),np.int64); ix=lambda x,y:2*((x%L)+L*(y%L)); fl=0
    s=lambda x,y:-1 if flux and x%2==0 and (y%4) in (1,2) else 1
    for x in range(L):
        for y in range(L):
            i=ix(x,y); A[i:i+2,i:i+2]+=Z; j=ix(x+1,y); A[j:j+2,i:i+2]+=s(x,y)*AX; A[i:i+2,j:j+2]-=s(x,y)*AX.T
            j=ix(x,y+1); A[j:j+2,i:i+2]+=AY; A[i:i+2,j:j+2]-=AY.T; fl+=s(x,y)*s(x,(y+1)%L)<0
    c=[2*(x+L*y)+a for x in range(4) for y in range(4) for a in (0,1)]; v=np.zeros((n,32),np.int64); v[c,range(32)]=1; w=v; out=[F(1)]
    for k in range(1,7): w=A.T@(A@w); out.append(F(int((w*v).sum()),32*4**k))      # |entries| <= 6^12 < 2^62
    return out,fl
t0,f0=traces(0); t1,f1=traces(1); print("   zero flux:",[str(t) for t in t0],"\n   one flux per 2x2 block:",[str(t) for t in t1]," fluxes",f1)
rep("flux pattern has 64 fluxes on 256 plaquettes",f1==64)
e=2*(sum(a*b for a,b in zip(q,t0))-sum(a*b for a,b in zip(p,t1))); print("   lower bound for e* =",float(e)); rep("e*/4 >= 1/50",e/4>=F(1,50))
# 3. trial vector for the vortex with switched-off bond
D=json.load(open(DATA+"/trial_vector.json")); S=[tuple(r) for r in D["sites"]]; v={}
for k,r in enumerate(S): v[r]=(D["vector"][2*k],D["vector"][2*k+1])
out={}
def put(r,a,b): o=out.get(r,(0,0)); out[r]=(o[0]+a,o[1]+b)
for (x,y),(c,d) in v.items():       # 2A acting on v
    put((x,y),2*d,-2*c); put((x+1,y),d-c,d-c); put((x-1,y),c+d,-(c+d))
    s=lambda x,y:0 if (x,y)==(0,0) else (-1 if y==0 and x<0 else 1)
    put((x,y+1),2*s(x,y)*d,0); put((x,y-1),0,-2*s(x,y-1)*c)
N2=sum(a*a+b*b for a,b in v.values()); H2=F(sum(a*a+b*b for a,b in out.values()),4); ov=abs(v[(0,0)][1])
# need ov/N - H/N >= 43/100 : ov - 43/100 N >= H, both sides squared with N^2=N2
def isq(fr,up,sc=10**12):
    import math; t=fr*sc*sc; r=math.isqrt(t.numerator//t.denominator); return F(r+(1 if up else 0),sc)
rep("alpha >= 43/100 (overlap minus residual = %.5f)"%(float(ov)/N2**.5-(float(H2)/N2)**.5), F(ov)-F(43,100)*isq(F(N2),True)>=isq(H2,True))
a2=F(43,100)**2; x=F(9,100); G=1
rep("no level with E^2 <= 9/100 during the rotation: ends G=0, G=1", x-F(1,4)<0 and x*(1+G*(1-a2)/(1-x))-G*a2<0)
print("RESULT certificates_a:","ALL OK" if ok else "FAILED")
