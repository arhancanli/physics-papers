# Lemma 3.1: are the staggered signs gauge equivalent (Z_2) to: crossing links +1, right half = minus the reflected left half? Linear system over GF(2)
import numpy as np, itertools
def solve(L,mu,bc):
    d=len(L); S=list(itertools.product(*[range(l) for l in L])); ix={s:i for i,s in enumerate(S)}
    s={}
    for x in S:
        for nu in range(d):
            y=list(x); y[nu]=(y[nu]+1)%L[nu]; y=tuple(y); e=(-1)**sum(x[:nu]); e*=bc if x[nu]==L[nu]-1 else 1; s[x,y]=e; s[y,x]=-e
    th=lambda x: tuple((1-c)%L[i] if i==mu else c for i,c in enumerate(x)); left=lambda x: 1<=x[mu]<=L[mu]//2
    rows=[];rhs=[]
    for (x,y),e in s.items():
        if left(x) and not left(y): rows.append({ix[x],ix[y]}); rhs.append(e==-1); assert y==th(x)
        if left(x) and left(y): rows.append({ix[x]}^{ix[y]}^{ix[th(x)]}^{ix[th(y)]}); rhs.append(e*s[th(x),th(y)]==1) # want g g s_theta = - g g s
    piv={}
    for r,b in zip(rows,rhs):
        r=set(r); b=bool(b)
        while r:
            p=max(r)
            if p in piv: r^=piv[p][0]; b^=piv[p][1]
            else: piv[p]=(r,b); break
        else:
            if b: return False
    return True
ok=True
for L in [(4,4),(6,4),(6,6),(8,4),(4,4,4),(4,4,4,4),(6,4,4,4)]:
    print(L,"antiperiodic",[solve(L,mu,-1) for mu in range(len(L))],"periodic",[solve(L,mu,1) for mu in range(len(L))])
    ok&=all(solve(L,mu,-1) for mu in range(len(L))) and not any(solve(L,mu,1) for mu in range(len(L)))
print("RESULT signs",("PASS" if ok else "FAIL"))
