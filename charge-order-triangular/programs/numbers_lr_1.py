# Numbers of Table 2 (Lemma 5.3 and inequality (2.6)) by bisection.
import math
TAB={1.0:(.07862,3),1.5:(.05728,6),2.0:(.04875,9),3.0:(.04155,15),4.0:(.03822,21),5.0:(.03616,27)}   # cbar/V, m
QS={1.0:(283,400,1000),1.5:(472,700,1000),2.0:(647,1000,2000),3.0:(964,1500,3000),4.0:(1261,2000,4000),5.0:(1551,2500,5000)}
TS={1.0:((500,500),(1000,200)),1.5:((1000,1000),(2000,400)),2.0:((1500,1000),(3000,400)),3.0:((2000,1500),(4000,600)),4.0:((3000,2000),(5000,700)),5.0:((3000,2000),(5000,700))}
def kap(m):
    s=m+2; ku=s*s+16*s/3-1; kR=4*(m+1)+64/6; return 6+2*math.sqrt(kR/2)-.5+2*math.sqrt(3/11*ku)-3/11
def alphaT(m):
    D=6*(m+1)**2+8*(m+1)-1; zmax=(1/(D-1))*((D-1)/D)**D; a=0.
    lo,hi=0.,40.
    for _ in range(200):
        a=(lo+hi)/2
        if 4*math.exp(-a)+math.exp(-4*a)<=zmax: hi=a
        else: lo=a
    return hi,D
def eps(c,m,t,T,g):
    k=kap(m); a,D=alphaT(m); a+=math.log(g)/6; X=c-k*t-a*T
    if X<=0: return None
    f=lambda y: math.sqrt(12*y)-y if y<=3 else 3.
    h=lambda P: P*math.log(1/((D-1)*P)) if P<=1/((D-1)*math.e) else 1/((D-1)*math.e)
    G=lambda E: X*E-t*f(2*E)-T*h(E/6)
    lo,hi=0.,(3*t+T)/X+1
    # right side / E is decreasing, so there is one sign change
    lo=1e-300
    for _ in range(4000):
        mid=(lo+hi)/2 if hi<1e-290 or hi/lo<4 else math.sqrt(lo*hi)
        if G(mid)>0: hi=mid
        else: lo=mid
        if hi/lo<1+1e-12: break
    return 3*hi/8*(1+1e-9)
if __name__=="__main__":
    for d,(c,m) in sorted(TAB.items()):
        k=kap(m); a,D=alphaT(m); t0=c/(k+math.sqrt(18)-2)
        print("d/a=%g m=%d c=%.4f kappa=%.3f Delta=%d alpha=%.3f  t0/V=1/%.1f  Tmax/V(t=0)=%.5f"%(d,m,c,k,D,a,1/t0,c/a),
          " eps(T=0):",["1/%d:%.4f"%(q,eps(c,m,1/q,0,2)) for q in QS[d]]," eps(electrons):",["t=1/%d,T=1/%d:%.4f"%(q,p,e) if (e:=eps(c,m,1/q,1/p,2)) else "-" for q,p in TS[d]])
