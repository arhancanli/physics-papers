# brute-force test of the counting constants of Section 4 on all fixed polyominoes with at most 7 cells and random sets: sum over bonds touching X of kappa^(6-2m) <= C b(X), bonds <= 6 b(X), |X| <= b^2/16
import random
k=.76; D=((1,0),(0,1),(-1,0),(0,-1)); C=max(2/q*((4-q)/2*(k**(6-4*q)+k**6)+2*c*k**6) for q,c in((1,0),(2,1),(3,2),(4,4)))
def test(X):
    b=sum((x+a,y+c) not in X for x,y in X for a,c in D); near={(x+i,y+j) for x,y in X for i in(-1,0,1) for j in(-1,0,1)}
    nc=lambda s: len({(s[0]+i,s[1]+j) in X for i in(-1,0,1) for j in(-1,0,1)})>1
    seen=set(); t=0.; n=0
    for s in near:
        for a,c in D:
            z=(s[0]+a,s[1]+c); f=(min(s,z),max(s,z))
            if f in seen: continue
            seen.add(f)
            if (s in X)!=(z in X) or not(nc(s) or nc(z)): continue
            m=sum(((w[0]+p,w[1]+q) in X)!=(w in X) for w in(s,z) for p,q in D); t+=k**(6-2*m); n+=1
    return t/(C*b),n/(6*b),len(X)*16/b**2
lev={frozenset({(0,0)})}; best=[0,0,0]; cnt=0
for size in range(1,8):
    for X in lev: best=[max(u,v) for u,v in zip(best,test(X))]; cnt+=1
    nw=set()
    if size<7:
        for X in lev:
            for x,y in X:
                for a,c in D:
                    Y=X|{(x+a,y+c)}; mx=min(p for p,_ in Y); my=min(q for _,q in Y); nw.add(frozenset((p-mx,q-my) for p,q in Y))
    lev=nw
random.seed(1)
for _ in range(4000):
    m=random.randint(2,7); p=random.random(); X=frozenset((x,y) for x in range(m) for y in range(m) if random.random()<p)
    if X: best=[max(u,v) for u,v in zip(best,test(X))]; cnt+=1
print('RESULT C %.4f sets %d largest ratios (must be <= 1): kappa sum %.4f, bonds %.4f, area %.4f'%(C,cnt,*best))
