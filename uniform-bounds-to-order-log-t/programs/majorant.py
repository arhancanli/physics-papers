# The recursions (7.1), (7.2): least solution at x = c/(J+n) with all analytic constants set to one, and coefficients.  usage: majorant.py [CSV]
import math, sys
C0=16*math.e
def least(J,n,x):
    H=3*J; U=b=0.
    for _ in range(4000):
        if b>=0.5: return None
        X=x/(1-b)**2; t=0.
        for s in range(2,n+1):
            y=s*math.log(C0*s*U) if U>0 else -1e9
            if y>50: return None
            t+=math.exp(y)
        U2=X+H*t; b2=H*(C0*(U2-X)+t)
        if abs(U2-U)<=1e-13*U2 and abs(b2-b)<=1e-13*max(b2,1e-300): return U2,b2
        U,b=U2,b2
        if U>1: return None
    return None
def logcoef(H,N):                     # logarithms of the coefficients u_m of U = X + H sum_{s>=2} (4s)^(2s)/s! U^s ; integers, truncated at order N
    c=[0,0]+[-(-(4*s)**(2*s)//math.factorial(s)) for s in range(2,N+1)]   # rounded up
    u=[0]*(N+1); u[1]=1; pw=[None,u]
    P=[[0]*(N+1) for _ in range(N+1)]; P[1][1]=1
    for m in range(2,N+1):
        for s in range(2,m+1): P[s][m]=sum(P[s-1][m-i]*u[i] for i in range(1,m-s+2))
        u[m]=H*sum(c[s]*P[s][m] for s in range(2,m+1)); P[1][m]=u[m]
    return [math.log(v) if v else None for v in u]
ok=None
for c in (1e-4,3e-5,1e-5,3e-6,1e-6):
    w=0
    for J in (1,3,10,30,100,1000):
        for n in (2,3,5,10,30,100,300):
            r=least(J,n,c/(J+n)); w=max(w,r[1]/(J*c/(J+n))**2) if r and w is not None else None
            if w is None: break
        if w is None: break
    print("c = %g: a solution for all J and n tested: %s%s"%(c,"yes" if w else "no",", largest b/(Jx)^2 = %.3g"%w if w else "")); ok=ok or (c if w else None)
rows=[]
for H in (10,30,100):
    L=logcoef(H,60); rows+=[(H,m,math.exp(L[m]/(m-1))) for m in range(2,61)]
    print("H = %d: u_m^(1/(m-1))/(H+m) for m = 2, 10, 20, 40, 60: "%H+", ".join("%.0f"%(math.exp(L[m]/(m-1))/(H+m)) for m in (2,10,20,40,60)))
if len(sys.argv)>1:
    with open(sys.argv[1],"w") as f: f.writelines("%d,%d,%.6e\n"%r for r in rows)
print("RESULT OK: largest c tested with a solution %g"%ok if ok else "RESULT NOT OK")
