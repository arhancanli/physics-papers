# the finite lemma in exact rational arithmetic: strip of columns i and rows j, rungs D[i][j], links h[i] equal in all rows,
# source at the top row of column s, equal sinks in column 0, last column has mean zero. D <= E gives u_D >= u_E along the top row.
from fractions import Fraction as F; import random
random.seed(7); m,n=6,4
def solve(h,D,s,top=True):
    N=m*n; A=[[F(0)]*(N+1) for _ in range(N)]; k=lambda i,j:i*n+j
    def link(a,b,g): A[a][a]+=g;A[b][b]+=g;A[a][b]-=g;A[b][a]-=g
    for i in range(m):
        for j in range(n):
            if i<m-1: link(k(i,j),k(i+1,j),h[i][j])
            if j<n-1: link(k(i,j),k(i,j+1),D[i][j])
    for j in range(n): A[k(0,j)][N]-=F(1,n)
    A[k(s,n-1)][N]+=1; A[N-1]=[F(int(q>=N-n)) for q in range(N)]+[F(0)]
    for p in range(N):
        r=next(r for r in range(p,N) if A[r][p]); A[p],A[r]=A[r],A[p]; v=A[p][p]; A[p]=[x/v if x else x for x in A[p]]
        for r in range(N):
            if r!=p and A[r][p]: f=A[r][p]; A[r]=[x-f*y if y else x for x,y in zip(A[r],A[p])]
    return [[A[k(i,j)][N] for j in range(n)] for i in range(m)]
q=lambda:F(random.randint(1,9),random.randint(1,9)); T=120; good=order=0; bad=[0,0,0]
for _ in range(T):
    x=[q() for _ in range(m)]; h=[[x[i]]*n for i in range(m)]; s=random.randrange(1,m)
    E=[[q() for _ in range(n-1)] for _ in range(m)]; D=[[e*F(random.randint(0,4),4) for e in r] for r in E]; W=[[q() for _ in range(n-1)] for _ in range(m)]
    a,b,w=solve(h,D,s),solve(h,E,s),solve(h,W,s); good+=all(a[i][-1]>=b[i][-1] for i in range(m)); order+=all(b[i][j]<=b[i][j+1] for i in range(m) for j in range(n-1))
    bad[0]+=any(w[i][-1]<b[i][-1] for i in range(m)); bad[1]+=any(a[i][0]<b[i][0] for i in range(m))
    g=[[q() for _ in range(n)] for _ in range(m)]; c,d=solve(g,D,s),solve(g,E,s); bad[2]+=any(c[i][-1]<d[i][-1] for i in range(m))
print('exact: D <= E raises the whole top row in',good,'of',T,'strips; the potential never falls towards the top in',order,'of',T)
print('controls that must fail: D not ordered',bad[0],'| reading at the opposite rim',bad[1],'| links different from row to row',bad[2],'violations of',T)
print('strip.py','PASSED' if good==order==T and min(bad)>0 else 'FAILED')
