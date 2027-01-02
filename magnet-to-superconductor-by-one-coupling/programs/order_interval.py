# The right side of formula (3) in interval arithmetic with outward rounding (every operation is followed by nextafter).
# (S/3)_+ E^-1/2 etc. fall in each p_i, so on a cell the value at the lower corner is an upper bound, at the upper corner a lower bound.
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
U=[0.,0.,0.]; L=[0.,0.,0.]; 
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
    w=up(S/3); r=dn(np.sqrt(E)); f1=up(w/r); f2=up(S*f1); f3=up(w/E)
    for q,f in enumerate((f1,f2,f3)): U[q]=add(U[q],summ(up(m*f),1),1)
    S=dn(dn(cl[i+1]+cl[J+1])+cl[K+1]); pos=S>0; S=S[pos]; m=mult[pos]; E=up(3-S); w=dn(S/3); r=up(np.sqrt(E)); f1=dn(w/r); f2=dn(S*f1); f3=dn(w/E)
    for q,f in enumerate((f1,f2,f3)): L[q]=add(L[q],summ(dn(m*f),0),0)
n3=iv.mpf(N)**3; h=iv.pi/N
# origin cell [0,h]^3: 1-cos p >= p^2 (1/2 - h^2/24) =: k p^2; cell inside the octant ball of radius sqrt3 h
k=iv.mpf(1)/2-h*h/24; o1=(iv.pi/2)*(3*h*h/2)/iv.sqrt(k)/iv.pi**3; o3=(iv.pi/2)*(iv.sqrt(3)*h)/k/iv.pi**3
Iu=[iv.mpf(U[0])/n3+o1, iv.mpf(U[1])/n3+3*o1, iv.mpf(U[2])/n3+o3]; Il=[iv.mpf(x)/n3 for x in L]
print("N",N,"brackets:",["%.5f..%.5f"%(float(mp.mpf(a.a)),float(mp.mpf(b.b))) for a,b in zip(Il,Iu)])
ln16=iv.log(16)
def rhs(T,y,B,I,ln=ln16):
    T=iv.mpf(Fr(T).numerator)/Fr(T).denominator; y=iv.mpf(Fr(y).numerator)/Fr(y).denominator; B=iv.mpf(Fr(B).numerator)/Fr(B).denominator; I=[iv.mpf(x.b) for x in I]
    tau=1-T*ln/3; return tau/y-iv.sqrt(I[0]*(3*(1-1/y)*tau*I[0]+B*I[1]))/2-T*I[2]/2
lo=lambda x:float(mp.mpf(x.a)); hi=lambda x:float(mp.mpf(x.b))
for name,B,T,lim in (("magnet",Fr(8,9),"136/1000",.0365),("pairs",Fr(5,4),"87/1000",.0238)):
    a,b=lo(rhs(0,5,B,Iu)),lo(rhs(T,5,B,Iu)); check(name+", every ratio of the couplings",a>=lim and b>0,"order at T = 0 at least %.4f, at T = %.3f V still at least %.4f"%(a,float(Fr(T)),b))
print("r, lower bounds at T = 0, magnet and pairs:"); print("  ".join("%.1f %.3f %.3f"%(j/10,lo(rhs(0,3+2*Fr(j,10),Fr(7,9)+Fr(j,90),Iu))-5e-4,lo(rhs(0,2+3*Fr(j,10),1+Fr(j,40),Iu))-5e-4) for j in range(11)))
I0=[iv.mpf([x.a,x.a]) for x in Il]; w=[hi(rhs(0,5,Fr(5,2),I0)),hi(rhs(0,6,Fr(5,4),I0)),hi(rhs("1/5",5,Fr(5,4),I0))]
check("controls: cap 5/2, six components, T = .2 V must all give nothing",max(w)<0,"%.4f %.4f %.4f"%tuple(w))
w=lo(1-iv.sqrt(3)/4*Iu[0]*iv.sqrt(20/(1-iv.mpf(136)/1000*ln16/3))); check("the bound grows with the bond energy",w>0,"slope at least %.2f"%w)
end()
