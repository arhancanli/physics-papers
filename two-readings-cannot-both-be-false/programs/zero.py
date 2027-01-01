# planar networks in exact arithmetic: reading zero <=> one connected zero-resistance cluster touches both arcs; negative never
from fractions import Fraction as F; import random
random.seed(2); n=5
def run(miss=0):
    N=n*n; par=list(range(N)); pr=random.uniform(.15,.55); E=[]
    def f(a):
        while par[a]!=a: a=par[a]
        return a
    for i in range(n):
        for j in range(n):
            for a,b in ((i+1,j),(i,j+1)):
                if a<n and b<n:
                    if random.random()<pr: par[f(i*n+j)]=f(a*n+b)
                    elif random.random()<miss: pass          # a missing link: holes and cracks
                    else: E.append((i*n+j,a*n+b,F(random.randint(1,9))))
    root=sorted({f(a) for a in range(N)}); pos={r:i for i,r in enumerate(root)}; M=len(root); A=[[F(0)]*(M+2) for _ in range(M)]
    for a,b,g in E:
        a,b=pos[f(a)],pos[f(b)]
        if a!=b: A[a][a]+=g;A[b][b]+=g;A[a][b]-=g;A[b][a]-=g
    b=[i*n for i in range(n-1)]+[(n-1)*n+j for j in range(n-1)]+[i*n+n-1 for i in range(n-1,0,-1)]+list(range(n-1,0,-1)); L=len(b)
    p=sorted(random.sample(range(L),4)); c=[pos[f(b[x])] for x in p]
    arc=lambda i:{pos[f(b[x%L])] for x in range(p[i],p[(i+1)%4]+(L if i==3 else 0)+1)}; a12,a23,a34,a41=map(arc,range(4))
    size={}; 
    for x in range(N): size[pos[f(x)]]=size.get(pos[f(x)],0)+1
    K={r for r in size if size[r]>1}
    for s,(i,j) in enumerate(((0,1),(1,2))): A[c[i]][M+s]+=1; A[c[j]][M+s]-=1
    def cut(P,Q):                                  # does one node or cluster separate the contact pairs P and Q?
        for v in range(M):
            seen={c[i] for i in P}-{v}; todo=list(seen)
            while todo:
                x=todo.pop()
                for y in range(M):
                    if y!=v and y not in seen and A[x][y]: seen.add(y); todo.append(y)
            if not seen&({c[i] for i in Q}-{v}): return True
        return False
    seen={0}; todo=[0]
    while todo:
        x=todo.pop()
        for y in range(M):
            if y not in seen and A[x][y]: seen.add(y); todo.append(y)
    if len(seen)<M: return None
    sep=(cut((0,1),(2,3)),cut((1,2),(3,0)))
    A[0]=[F(int(q==0)) for q in range(M)]+[F(0)]*2
    for q in range(M):
        r=next(r for r in range(q,M) if A[r][q]); A[q],A[r]=A[r],A[q]; v=A[q][q]; A[q]=[x/v if x else x for x in A[q]]
        for r in range(M):
            if r!=q and A[r][q]: g=A[r][q]; A[r]=[x-g*y if y else x for x,y in zip(A[r],A[q])]
    V=lambda s,i:A[c[i]][M+s]
    return V(0,3)-V(0,2), V(1,0)-V(1,3), bool(K&a41&a23), bool(K&a12&a34), bool(K&a12&a23&a34&a41), bool(K&a41) and bool(K&a23), sep
T=300; res=[run() for _ in range(T)]; one=sum((r[0]==0)==r[2] and (r[1]==0)==r[3] for r in res); both=sum((r[0]==0 and r[1]==0)==r[4] for r in res); neg=sum(min(r[:2])<0 for r in res); wrong=sum((r[0]==0)!=r[5] for r in res)
print('exact, networks of 25 nodes: single reading zero <=> one cluster joins the two arcs:',one,'of',T,'| both zero <=> one cluster touches all four arcs:',both,'of',T,'| negative readings:',neg)
print('cases met: first zero',sum(r[0]==0 for r in res),', second zero',sum(r[1]==0 for r in res),', both',sum(r[0]==r[1]==0 for r in res)); print('control that must fail, two different clusters allowed:',wrong,'mismatches')
broken=[r for r in (run(.25) for _ in range(900)) if r]; k=sum((r[0]==0)==r[6][0] and (r[1]==0)==r[6][1] for r in broken); nb=sum(min(r[:2])<0 for r in broken)
print('networks with missing links: reading zero <=> one node or cluster separates the pairs:',k,'of',len(broken),'| negative readings:',nb)
print('zero.py','PASSED' if one==both==T and neg==nb==0 and k==len(broken)>200 and wrong>0 and sum(r[0]==r[1]==0 for r in res)>20 else 'FAILED')
