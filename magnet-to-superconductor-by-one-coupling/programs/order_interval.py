# The right side of formula (3) in interval arithmetic with outward rounding (every operation is followed by nextafter).
# I = mean of (S/3)_+ ((3+S)/E)^1/2, J = mean of (S/3)_+ / E: both fall in each p_i, so on a cell the value at the lower corner is an upper bound, at the upper corner a lower bound.
import numpy as np, sys, resource
bad=0
def check(name,cond,info=""):
    global bad; bad+=not cond; print(("ok   " if cond else "FAIL ")+name+(": "+info if info else ""),flush=True)
def end():
    import resource,sys; print("peak memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3))); print("ALL OK" if not bad else "FAILED"); sys.exit(bad>0)
from mpmath import iv, mp
from fractions import Fraction as Fr
iv.prec=80; N=int(sys.argv[1]) if len(sys.argv)>1 else 500; up=lambda a:np.nextafter(a,np.inf); dn=lambda a:np.nextafter(a,-np.inf)
def fl(x,hi):
    f=float(mp.mpf(x.b if hi else x.a)); return float(np.nextafter(f,np.inf if hi else -np.inf))
cu=np.array([fl(iv.cos(iv.pi*i/N),1) for i in range(N+1)]); cl=np.array([fl(iv.cos(iv.pi*i/N),0) for i in range(N+1)])
cu=np.minimum(cu,1.); 
U=[0.,0.]; L=[0.,0.]; 
def add(a,b,hi): return float(up(a+b)) if hi else float(dn(a+b))
def summ(v,hi):   # rigorous sum: float sum of m nonnegative numbers, relative error below m*2^-52
    s=float(v.sum()); m=v.size; return s*(1+ (m+4)*2.3e-16) if hi else s*(1-(m+4)*2.3e-16)
for i in range(N):
    j=np.arange(i,N)
    # sorted triples i<=j<=k with multiplicity 6,3,1
    J,K=np.meshgrid(j,j,indexing="ij"); ok=K>=J; J=J[ok];K=K[ok]
    mult=np.where((J==i)&(K==i),1.,np.where((J==i)|(J==K),3.,6.))
    S=up(up(cu[i]+cu[J])+cu[K]); pos=S>0; 
    if not pos.any() : break
    S=S[pos]; m=mult[pos]; E=dn(3-S); sing=E<=1e-14
    if sing.any(): assert i==0 and sing.sum()==1; S=S[~sing];m=m[~sing];E=E[~sing]
    w=up(S/3); f1=up(w*up(np.sqrt(up(up(3+S)/E)))); f3=up(w/E)
    for q,f in enumerate((f1,f3)): U[q]=add(U[q],summ(up(m*f),1),1)
    S=dn(dn(cl[i+1]+cl[J+1])+cl[K+1]); pos=S>0; S=S[pos]; m=mult[pos]; E=up(3-S); w=dn(S/3); f1=dn(w*dn(np.sqrt(dn(dn(3+S)/E)))); f3=dn(w/E)
    for q,f in enumerate((f1,f3)): L[q]=add(L[q],summ(dn(m*f),0),0)
n3=iv.mpf(N)**3; h=iv.pi/N
# origin cell [0,h]^3: 1-cos p >= p^2 (1/2 - h^2/24) =: k p^2; cell inside the octant ball of radius sqrt3 h
k=iv.mpf(1)/2-h*h/24; o1=(iv.pi/2)*(3*h*h/2)/iv.sqrt(k)/iv.pi**3; o3=(iv.pi/2)*(iv.sqrt(3)*h)/k/iv.pi**3
Iu=[iv.mpf(U[0])/n3+iv.sqrt(6)*o1, iv.mpf(U[1])/n3+o3]; Il=[iv.mpf(x)/n3 for x in L]
lo=lambda x:float(mp.mpf(x.a)); hi=lambda x:float(mp.mpf(x.b)); q=lambda x:iv.mpf(Fr(x).numerator)/Fr(x).denominator
print("N",N,"I and J:",["%.5f to %.5f"%(lo(a),hi(b)) for a,b in zip(Il,Iu)]); I,J=[iv.mpf(x.b) for x in Iu]; I_,J_=[iv.mpf(x.a) for x in Il]; ln16=iv.log(16)
def rhs(T,y,I,J): y=q(y); tau=1-q(T)*ln16/3; return tau/y-iv.sqrt((1-1/y)*tau)*I/2-q(T)*J/2
a,b=lo(rhs(0,5,I,J)),lo(rhs("19/100",5,I,J)); check("formula (3), both kinds, every ratio",a>=.042 and b>0,"order at T = 0 at least %.4f, at T = .19 V still at least %.5f"%(a,b))
print("r, lower bounds at T = 0, magnet and pairs (rounded down):"); print("  ".join("%.1f %.3f %.3f"%(j/10,lo(rhs(0,3+2*Fr(j,10)**2,I,J))-5e-4,lo(rhs(0,2+3*Fr(j,10)**2,I,J))-5e-4) for j in range(11)))
w=[hi(rhs(0,7,I_,J_)),hi(rhs("1/4",5,I_,J_))]; check("controls: seven components, T = .25 V must give nothing",max(w)<0,"%.4f %.4f"%tuple(w))
w=lo(1-I*iv.sqrt(20/q("1/5"))/4); check("the right side grows with the bond energy for tau > .2",w>0,"slope at least %.2f"%w)
end()
