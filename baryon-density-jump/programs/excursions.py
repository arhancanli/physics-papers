# Excursions, counted by enumeration.
# (1) Lemma 5.1: excursions of baryon lines in 3+1 dimensions for random sets A of base sites on the space torus 4^3, against 7^(r-1) + (r-2) 7^(r-2) per boundary bond.
# (2) Lemma 8.3: quark lines may turn back at once with another colour; the number of DISTINCT vertical links of an excursion with r extra sites is at most r-1
#     (the number of vertical steps is not: r = 2 has 2).
import random, itertools, collections
random.seed(3); L=4; dirs=[(1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),(0,0,1,0),(0,0,-1,0),(0,0,0,1),(0,0,0,-1)]
sites=list(itertools.product(range(L),repeat=3)); nbr=lambda x:[tuple((x[i]+d[i])%L for i in range(3)) for d in dirs[:6]]
worst=collections.defaultdict(float)
def exc(A,x,R):
    cnt=[0]*(R+1); p0=x+(0,); path=[p0]
    def go(p,r):
        if r and p[3]==0: cnt[r]+=1
        if r==R: return
        for d in dirs:
            q=tuple((p[i]+d[i])%L for i in range(3))+(p[3]+d[3],)
            if q[3]<0 or q in path or (q[3]==0 and q[:3] in A): continue
            path.append(q); go(q,r+1); path.pop()
    go(p0,0); return cnt
R=4
for tr in range(10):
    n=random.choice((1,2,4,8,16)); A={random.choice(sites)}
    while len(A)<n:
        y=random.choice(nbr(random.choice(sorted(A)))) if random.random()<.8 else random.choice(sites); A.add(y)
    bd=sum(1 for x in A for y in nbr(x) if y not in A); tot=[0]*(R+1); rr=R if n<=2 else 4
    for x in A:
        c=exc(A,x,rr)
        for r in range(rr+1): tot[r]+=c[r]
    for r in range(1,rr+1): worst[r]=max(worst[r],tot[r]/bd/(7**(r-1)+max(r-2,0)*7**max(r-2,0)*(r>2)))
print('excursions / bound, r = 1..4:',' '.join('%.3f'%worst[r] for r in range(1,R+1)))
res={}
def go2(path,links,vs,R):
    p=path[-1]; r=len(path)-1
    if r and p[1]==0: a=res.setdefault(r,[0,0]); a[0]=max(a[0],vs); a[1]=max(a[1],len(links))
    if r==R: return
    for dx,dt in ((1,0),(-1,0),(0,1),(0,-1)):
        if p[1]+dt<0: continue
        for c in range(3):
            q=(p[0]+dx,p[1]+dt,c)
            if q in path: continue
            go2(path+[q],links|({(p[0],min(p[1],q[1]))} if dt else set()),vs+(dt!=0),R)
go2([(0,0,0)],frozenset(),0,5)
print('quark excursions, r: [largest number of vertical steps, of distinct vertical links]:',res)
ok=max(worst.values())<=1 and all(v[1]<=max(r-1,0) for r,v in res.items())
print('RESULT excursions '+('PASS' if ok else 'FAIL'))
