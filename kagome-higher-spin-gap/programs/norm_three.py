# norm_three.py TABLE : third program for the norm certificates, TABLE made by norm_table; exact check (rational arithmetic) of the norm certificates for the patch of three hexagons.
# seed (no closed neighbour, all fluxes): A = all strand sets through w, K = the others. f0 <= 2 eps/(1+eps) if (Abar+eps*Kbar) y <= 8 eps y with y > 0 (8 coverings per leg pattern).
# step (n closed): A = through w, not n; K = neither w nor n. Same inequality gives f.
import sys, math
import numpy as np
from fractions import Fraction as F
from array import array
buf=array("i")
for l in open(sys.argv[1]): buf.extend(map(int,l.split()))
T=np.frombuffer(buf,dtype=np.int32).reshape(-1,5); bs=[int(x) for x in np.union1d(T[:,0],T[:,1])]; ix={b:i for i,b in enumerate(bs)}; n=len(bs); assert n==256
Q=10**9
def pw(d,e2): # integer upper bound of Q*d^(e2/2)
    if e2%2==0: return -((-Q*d**(e2//2+50))//d**50) if e2//2>-50 else 1
    r=math.isqrt(d*Q*Q)+1; k=(e2-1)//2; return -((-r)//d**(-k)) if k<=0 else r*d**k
def mats(d,mode):
    A=np.zeros((n,n),dtype=object); K=np.zeros((n,n),dtype=object); A[:]=0; K[:]=0
    for r in range(len(T)):
        b,c,cl,e,m=map(int,T[r])
        if mode=="step" and cl>=2: continue
        t=A if cl in (1,2) else K; t[ix[b],ix[c]]+=m*pw(d,e)
    return A,K
def run(d,mode,epsden=None):
    A,K=mats(d,mode); a=A.astype(float)/Q; k=K.astype(float)/Q
    def pf(e):
        M=a+e*k; y=np.ones(n)
        for _ in range(400): z=M@y; l=z.max(); y=z/l
        return l,y
    if epsden is None:
        lo,hi=0.,1.
        if pf(1.)[0]>=8: return None
        for _ in range(25):
            m=(lo+hi)/2
            if pf(m)[0]<8*m: hi=m
            else: lo=m
        e=F(math.ceil(hi*5000)+1,5000)
    else: e=F(1,epsden)
    l,y=pf(float(e)); Y=np.array([int(t*10**7)+1 for t in y],dtype=object); p,q=e.numerator,e.denominator
    L=(q*A+p*K).dot(Y); ok=all(L[i]<=8*p*Q*Y[i] for i in range(n)); return e,2*e/(1+e),ok,l/8/float(e)
print("largest exponent",int(T[:,3].max()))
for d in range(6,17):
    r=run(d,"seed"); s=run(d,"step")
    g=lambda r:"no bound" if r is None else "eps %s f <= %.5f exact %s"%(r[0],float(r[1]),"OK" if r[2] else "FAIL")
    line="d %d nothing closed: %s | n closed: %s"%(d,g(r),g(s))
    if r and s:
        f0,f=r[1],s[1]; K=max(F(0),(31*f0-1)/(1-f0)); line+=" | K' = %.3f, f(31+K') = %.4f %s"%(float(K),float(f*(31+K)),"OK" if r[2] and s[2] and f*(31+K)<1 else "no")
    print(line,flush=True)
