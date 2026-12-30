# Two holes: comparison function phi(r) (class table) by linear programs. Point = dict J V t tp us R (t = 0 allowed: limit J -> infinity in units of J).
import numpy as np, math, subprocess, os
from scipy.optimize import linprog
S=os.environ.get("BIN",".")
def line(p): return " ".join("%.15g"%p[k] for k in ("J","V","t","ut","us"))+"\n"
def cls(x,y): x,y=abs(x),abs(y);return (max(x,y),min(x,y))
DG=((1,1),(1,-1),(-1,1),(-1,-1))
def tables(p):
    r=lambda n:[l.split() for l in subprocess.run([S+"/labels_a",str(n)],input=line(p),capture_output=True,text=True).stdout.splitlines()]
    T1=float(r(1)[0][2]);W={cls(int(a[2])-int(a[0]),int(a[3])-int(a[1])):float(a[4]) for a in r(2)}
    W={c:v+p["V"]/math.hypot(*c) for c,v in W.items()}
    for x in range(0,p["R"]+5):
        for y in range(0,x+1):
            if 3<x+y<=p["R"]+4: W[(x,y)]=2*T1+p["V"]/math.hypot(x,y)
    return T1,W
def lp(W,tp,e,R,par,slack=None):
    C=[c for c in W if (c[0]+c[1])%2==par and sum(c)<=R];ix={c:i for i,c in enumerate(C)};m=len(C);A=[];b=[]
    for c in W:
        if (c[0]+c[1])%2!=par or sum(c)>R+2: continue
        s=slack(c) if slack else 0;row=np.zeros(m);rhs=0.0
        if c in ix: row[ix[c]]+=W[c]-e-s
        else: rhs-=W[c]-e-s
        for d in DG:
            q=cls(c[0]+d[0],c[1]+d[1])
            if q==(0,0): continue
            if q in ix: row[ix[q]]-=2*tp
            else: rhs+=2*tp
        n=abs(row).max() if abs(row).max()>0 else 1;A.append(-row/n);b.append(-rhs/n)
    r=linprog(np.ones(m)*1e-3,A_ub=np.array(A),b_ub=np.array(b),bounds=[(1e-9,None)]*m,method="highs")
    return {c:r.x[i] for c,i in ix.items()} if r.status==0 else None
def pair(p,sb=0.15,back=2e-4):
    # largest ut such that the even sector (which contains the x states) is feasible at e*; sb: slack beyond R; back: safety distance (times J/9)
    p=dict(p);R=p["R"];J=p["J"];u=J/9;slack=lambda c:sb*u if sum(c)>R else 0.0
    def ev(ut):
        p["ut"]=ut;T1,W=tables(p);a,b=2*J,4*J+p["V"]
        for _ in range(42):
            m=(a+b)/2
            if lp(W,p["tp"],m,R,1,slack) is not None: a=m
            else: b=m
        return a-back*u,T1,W
    lo,hi=J,2*J
    for _ in range(26):
        ut=(lo+hi)/2;e,T1,W=ev(ut)
        if lp(W,p["tp"],e,R,0,slack) is not None: lo=ut
        else: hi=ut
    e,T1,W=ev(math.floor(lo/J*1e6)/1e6*J);po=lp(W,p["tp"],e,R,1,slack);pe=lp(W,p["tp"],e,R,0,slack)
    p.update(e=e,T1=T1,b1=T1-4*p["tp"]-e/2,phi={**po,**pe});return p
