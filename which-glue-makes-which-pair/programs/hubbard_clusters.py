# Nine repulsive Hubbard clusters, hopping -1, second method (sparse matrices, penalty for spin and momentum): must the lowest level of even N contain S=0 and trivial symmetry?
import numpy as np, scipy.sparse as sp, itertools, resource, sys
from scipy.sparse.linalg import eigsh
def half(L,k):
    B=[sum(1<<i for i in c) for c in itertools.combinations(range(L),k)]; return B,{m:i for i,m in enumerate(B)}
def hopm(L,k,bonds):
    B,ix=half(L,k); r=[];c=[];v=[]
    for m in B:
        for a,b in bonds:
            for i,j in ((a,b),(b,a)):
                if m>>j&1 and not m>>i&1:
                    q=m^(1<<j); s=bin(m&((1<<j)-1)).count('1')+bin(q&((1<<i)-1)).count('1'); r.append(ix[q|1<<i]);c.append(ix[m]);v.append(-(-1.)**s)
    return sp.csr_matrix((v,(r,c)),shape=(len(B),)*2)
def permm(L,k,p):
    B,ix=half(L,k); r=[];v=[]
    for m in B: o=[p[i] for i in range(L) if m>>i&1]; r.append(ix[sum(1<<i for i in o)]); v.append((-1.)**sum(x>y for a,x in enumerate(o) for y in o[a+1:]))
    return sp.csr_matrix((v,(r,range(len(B)))),shape=(len(B),)*2)
def dbl(L,k): B,_=half(L,k); return sp.diags([float(bin(a&b).count('1')) for a in B for b in B])
def spin2(L,k):                       # S^2 in Sz=0 : sum_ij S+_i S-_j
    B,ix=half(L,k); d=len(B); r=[];c=[];v=[]
    for iu,u in enumerate(B):
        for id_,w in enumerate(B):
            K=iu*d+id_
            for j in range(L):
                if not (u>>j&1 and not w>>j&1): continue
                for i in range(L):             # S+_i S-_j then sign through bit strings with (up block)(down block)
                    u1=u^(1<<j); w1=w|(1<<j)
                    if not (w1>>i&1 and not u1>>i&1): continue
                    u2=u1|(1<<i); w2=w1^(1<<i); s=bin(u&((1<<j)-1)).count('1')+bin(w&((1<<j)-1)).count('1')+bin(w1&((1<<i)-1)).count('1')+bin(u1&((1<<i)-1)).count('1')
                    r.append(ix[u2]*d+ix[w2]);c.append(K);v.append((-1.)**s)
    return sp.csr_matrix((v,(r,c)),shape=(d*d,)*2)
def level(H):
    if H.shape[0]<=400: e,v=np.linalg.eigh(H.toarray())
    else: e,v=eigsh(H,k=10,which='SA',tol=1e-10)
    o=np.argsort(e); e,v=e[o],v[:,o]; k=e<e[0]+1e-7; return e[0],np.linalg.qr(v[:,k])[0]
ring=lambda L:[(i,(i+1)%L) for i in range(L)]; cub=[(a,b) for a in range(8) for b in range(a+1,8) if bin(a^b).count('1')==1]
s8=[(x,y) for x in range(4) for y in range(2)]   # sqrt8 torus: x+4, and (2,2)
def red(x,y): 
    while y>=2: x-=2;y-=2
    while y<0: x+=2;y+=2
    return s8.index((x%4,y))
tor=sorted({tuple(sorted((s8.index(s),red(s[0]+a,s[1]+b)))) for s in s8 for a,b in ((1,0),(0,1))})
octa=[(a,b) for a in range(6) for b in range(a+1,6) if a+b!=5]
CL={'triangle':(3,ring(3),[[1,2,0]]),'plaquette = ring 4':(4,ring(4),[[1,2,3,0]]),'tetrahedron':(4,[(a,b) for a in range(4) for b in range(a)],[[1,2,3,0],[1,2,0,3]]),'ring 5':(5,ring(5),[[1,2,3,4,0]]),'ring 6':(6,ring(6),[[1,2,3,4,5,0]]),
 'octahedron':(6,octa,[[1,5,2,3,0,4],[0,2,4,1,3,5]]),'ring 8':(8,ring(8),[[1,2,3,4,5,6,7,0]]),'cube':(8,cub,[[1,3,0,2,5,7,4,6],[0,2,4,6,1,3,5,7]]),'square torus 8':(8,tor,[[red(x+1,y) for x,y in s8],[red(-y,x) for x,y in s8]])}
CL['octahedron + mirror']=(6,octa,CL['octahedron'][2]+[[5,1,2,3,4,0]])
CL['torus 8 + exchange']=(8,tor,CL['square torus 8'][2]+[[3,1,2,0,4,5,6,7]])   # sites 0 and 3 have the same four neighbours
def bottom(H):                        # lowest eigenvalue, fixed start vector, checked by the residual
    if H.shape[0]<=450: return np.linalg.eigvalsh(H.toarray())[0]
    v0=np.random.default_rng(3).normal(size=H.shape[0]); e,v=eigsh(H,k=3,which='SA',tol=1e-11,v0=v0,ncv=40); j=np.argmin(e); assert np.linalg.norm(H@v[:,j]-e[j]*v[:,j])<1e-7; return e[j]
print('energy by which the sector (S=0, trivial symmetry) lies above the lowest level, for U = 1, 4, 12 and (control) -4; 0 = inside the class pattern')
seen={}; bad=0
for nm,(L,bd,gens) in CL.items():
    es={tuple(sorted(b)) for b in bd}; assert all({tuple(sorted((g[a],g[b]))) for a,b in es}==es for g in gens),nm
    for N in range(2,2*L-1,2):
        k=N//2; T=hopm(L,k,bd); d=T.shape[0]; H0=sp.kron(T,sp.identity(d))+sp.kron(sp.identity(d),T); Db=dbl(L,k); Q=spin2(L,k)
        for g in gens: q=permm(L,k,g); q=sp.kron(q,q); Q=Q+2*sp.identity(d*d)-q-q.T
        out=[]
        for U in (1.,4.,12.,-4.): H=(H0+U*Db).tocsr(); out.append(bottom((H+20*Q).tocsr())-bottom(H))
        print(f'{nm:20s} N={N:2d}  '+'  '.join('%8.5f'%(0. if abs(x)<1e-7 else x) for x in out)+('   VIOLATES' if max(out[:3])>1e-6 else '')+('   CONTROL BAD' if out[3]>1e-6 else ''),flush=True)
        seen.setdefault(nm,[]).append(max(out[:3])>1e-6); bad+=out[3]>1e-6
v=[n for n in seen if any(seen[n])]; w=[n for n in v if '+' not in n]
print('9 clusters;',len(w),'break the pattern at some even N under turns and shifts; kept by:',[n for n in seen if n not in v],'; with the exchange of two sites with equal neighbours it breaks too:','torus 8 + exchange' in v)
pk=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10)
print('ALL AS EXPECTED' if len(w)==8 and len(v)==10 and bad==0 else 'PROBLEM','| peak %.0f MB'%pk)
