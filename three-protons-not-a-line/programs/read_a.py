"""reading of a record of program A in ball arithmetic: lower bound of E minus the repulsion of the protons, or None (used by cover_2.py)"""
import re
from seal import sealed
from flint import arb, fmpq
def q(i): return fmpq(int(i),64)
def Uf(a,b): return 1/a+1/b+1/(a+b)
def check(r):
    """certified lower bound of E_el at the node as arb, or None"""
    ia,ib=r["ia"],r["ib"]; a,b=q(ia),q(ib); U=Uf(a,b)
    if not r.get("ok") or not sealed(r): return None
    P=[]
    for s in (r["S"] if "S" in r else [r["s"]]):
        m=re.fullmatch(r"OK a (\S+) b (\S+) eps0 (\S+) nu (\S+) m (\d) j (\d) M \d+ pivot (\S+)",s.strip())
        if not m or float(m[1])!=ia/64 or float(m[2])!=ib/64 or not float(m[7])>0: return None
        P.append((int(m[5]),int(m[6]),arb(float(m[4])),float(m[3])))
    P={(m,j):(nu,e) for m,j,nu,e in P}
    if (0,0) not in P: return None
    if r["kind"]=="N0": return 2*P[0,0][0] if P[0,0][1]==0 and abs(2*P[0,0][0]+U-arb(r["z"]))<1e-9 else None
    if (1,0) not in P: return None
    w=r["Q"].split(); h=re.match(r"PART 0 1 n (\d+) nd (\d) z (\S+) eps0 (\S+) Q ",r["Q"])
    if not h: return None
    N=int(h[2]); z=arb(float(h[3])); e0=float(h[4]); lam=z-arb(U); k=w.index("Q")+1; X={}
    for p in range(N):
        for t in range(p+1): X[p,t]=arb(float(w[k]),float(w[k+1])*1.01+abs(float(w[k]))*2.3e-16); k+=2
    if w[k]!="N11" or any(e!=e0 for _,e in P.values()) or not 2*P[1,0][0]>=lam or float(h[3])!=r["z"]: return None
    J=0
    while (0,J) in P: J+=1
    al=[P[0,i][0] for i in range(J)]                 # level number i+1 (m=0) is >= al[i], all later ones >= al[-1]
    if not al[0]>lam or not al[0]+al[-1]>=lam or any(not al[i+1]>=al[i] for i in range(J-1)): return None
    if sum(1 for i in range(J-1) for t in range(i,J-1) if not al[i]+al[t]>=lam)>N: return None
    L={}                                             # Cholesky factorisation of -Q
    for p in range(N):
        for t in range(p+1):
            x=-X[p,t]-sum((L[p,i]*L[t,i] for i in range(t)),arb(0))
            if t<p: L[p,t]=x/L[t,t]
            elif x>0: L[p,p]=x.sqrt()
            else: return None
    return lam
