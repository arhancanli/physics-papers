# norm_one.py DUMP10 TDUMP10 DUMP13 TDUMP13   (made by: strands dump 10, tdump 10, dump 13, tdump 13). For even d the counts are signed; for odd d all signs are + (unsigned counts), which majorises both parities.
# Checked: with eps = 1/62 one has -eps rho^{n,w} <= rho^n - rho^{n,w} <= eps rho^{n,w} on ALL labels, hence f <= 2 eps/(1+eps) = 2/63 and 31 f = 62/63 < 1, for d = 10 and for every d >= 12.
# Method: rho^{n,w}/8 = 1 + K, (rho^n - rho^{n,w})/8 = A; Abar, Kbar = 256 x 256 matrices of the sums of |coefficient| * norm over the operators of a block. If a positive vector y has (Abar + eps Kbar) y <= eps y entrywise then
# rho(Abar + eps Kbar) <= eps, so |<x|A|x>| <= eps (|x|^2 - <y_x|Kbar|y_x>) <= eps <x|1+K|x>.  Tile: Kbar y <= q y with q < 1, so rho_T >= 2(1-q) > 0. Signs of the flux do not change moduli (every operator comes from one strand set).
# d >= 12: all signs dropped; every exponent of d is < 0, so all entries decrease with d and one check at d = 12 covers all d >= 12, even and odd.
import sys,math
from fractions import Fraction as Q
import numpy as np
S=10**12
def powers(d): # upper and lower bounds of d^(e/2) as fractions
    r=math.isqrt(d*S*S); lo,hi=Q(r,S),Q(r+1,S); assert lo*lo<=d<=hi*hi
    def p(e,up):
        q,o=divmod(e,2); v=Q(d)**q
        return v*(hi if up else lo) if o else v
    return p
U=10**15                                                       # matrix entries are kept as integers, unit 1/U, rounded up
def matrices(fn,d,absolute,cls):
    p=powers(d); idx={}; A={}; K={}; top=-99; memo={}
    for l in open(fn):
        r=l.split(); a,b,np_,idn=map(int,r[:4]); key=(np_,idn,tuple(r[4:]))
        if key not in memo:
            t=[tuple(map(int,z.split(','))) for z in r[4:]]; out=[]
            for cl in (0,1):
                T=[(e,c) for q,e,c in t if q==cl]
                if cl==1 and idn:
                    assert sum(c for e,c in T if e==0)==cls; T=[(e,c) for e,c in T if e!=0]      # the identity: D = D' exactly; the rest are loops
                if absolute: T=[(e,abs(c)) for e,c in T]
                if T: top=max(top,max(e for e,c in T)+np_)
                up=sum(c*p(e,c>0) for e,c in T); dn=sum(c*p(e,c<0) for e,c in T); v=max(up,-dn,Q(0))*p(np_,True)/cls; out.append(-((-v.numerator*U)//v.denominator))
            memo[key]=out
        i=idx.setdefault(a,len(idx)); j=idx.setdefault(b,len(idx)); x,y=memo[key]
        if x: A[i,j]=A.get((i,j),0)+x
        if y: K[i,j]=K.get((i,j),0)+y
    return len(idx),A,K,top
def perron(n,M):
    F=np.zeros((n,n))
    for (i,j),v in M.items(): F[i,j]=float(v)/U
    w,V=np.linalg.eigh((F+F.T)/2); y=np.abs(V[:,-1]); y/=y.max(); return [int(v*10**6)+1 for v in y]
def rows(n,M,y):
    r=[0]*n
    for (i,j),v in M.items(): r[i]+=v*y[j]
    return max(Q(r[i],y[i]*U) for i in range(n))
def patch(fn,d,absolute,eps):
    n,A,K,top=matrices(fn,d,absolute,8); M=A
    for k,v in K.items(): M[k]=M.get(k,0)+-((-v*eps.numerator)//eps.denominator)
    del K; return n,top,rows(n,M,perron(n,M))
def tile(fn,d,absolute):
    n,A,K,top=matrices(fn,d,absolute,2); assert not A; return n,top,rows(n,K,perron(n,K))
e=Q(1,62); ok=True
for name,fn,ft,d,ab in (("d = 10",sys.argv[1],sys.argv[2],10,False),("all d >= 12 (check at 12, signs dropped)",sys.argv[3],sys.argv[4],12,True)):
    if ab: assert all(int(z.split(",")[2])>0 for f in (fn,ft) for l in open(f) for z in l.split()[4:])
    n,top,w=patch(fn,d,ab,e); good=w<=e and (not ab or top<0); ok&=good
    print("patch",name,"patterns",n,"largest exponent of sqrt d",top,"weighted row sum/eps = %.4f"%float(w/e),"f <= 2/63, 31 f <= 62/63" if good else "NO")
    n,top,w=tile(ft,d,ab); good=w<1 and (not ab or top<0); ok&=good
    print("tile ",name,"patterns",n,"largest exponent",top,"|rho_T/2 - 1| <= %.4f"%float(w),"positive" if good else "NO")
print("RESULT exact norm certificate S = 9/2 and all S >= 11/2:","OK" if ok else "FAIL")
