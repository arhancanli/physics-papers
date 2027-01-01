# second program set, written separately: a DISC of kagome, the 13 triangles that touch the central triangle's three hexagons (9 legs, 24 spins); O on the central triangle.
# all boundary vectors; O invariant under spin rotations, so the sector S_z = 0 of the labels contains every multiplet.
import itertools, resource, numpy as np, scipy.sparse as sp, scipy.linalg as sl
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]; add=lambda p,q:(p[0]+q[0],p[1]+q[1])
pts=[(0,0),(1,0),(0,1)]; T=[]
for p in pts:
    for d in range(6):
        t=(p,add(p,U[d]),add(p,U[(d+1)%6]))          # anticlockwise corner points
        if frozenset(t) not in [frozenset(x) for x in T]: T.append(t)
st={}
for k,t in enumerate(T):
    for i in range(3): st.setdefault(frozenset((t[i],t[(i+1)%3])),[]).append((k,i))     # side i of triangle k, sides in anticlockwise order
inner=[e for e in st if len(st[e])==2]; legs=[e for e in st if len(st[e])==1]
assert len(T)==13 and len(legs)==9 and len(inner)==15
cen=[frozenset(x) for x in T].index(frozenset(pts)); mid=[e for e in inner if any(k==cen for k,_ in st[e])]; inner=mid+[e for e in inner if e not in mid]
pos={e:i for i,e in enumerate(inner)}; pos.update({e:15+i for i,e in enumerate(legs)}); side={(k,i):pos[e] for e in st for k,i in st[e]}
own={e:st[e][0] for e in legs}
# coverings: use of each inner spin (first or second triangle), legs used inside or not
cov={}
def rec(k,used,pairs):     # triangle by triangle
    if k==13:
        if all(i in used for i in range(15)): cov.setdefault(tuple(int(15+i in used) for i in range(9)),[]).append(tuple(pairs))
        return
    s=[side[k,i] for i in range(3)]; rec(k+1,used,pairs)
    for i in range(3):
        a,b=s[i],s[(i+1)%3]
        if a not in used and b not in used: rec(k+1,used|{a,b},pairs+[(a,b)])
rec(0,frozenset(),[])
print("label supports",len(cov),"coverings each",set(len(v) for v in cov.values()),flush=True)
q=2**-.5
labs=[l for l in itertools.product(range(3),repeat=9) if tuple(int(x==0) for x in l) in cov and l.count(1)==l.count(2)]; ix={l:i for i,l in enumerate(labs)}; n=len(labs); print("labels in the sector S_z=0:",n)
rho=np.zeros((n,n)); N=np.zeros((n,n))
sw=np.arange(2**15); b0,b1=(sw&1),(sw>>1)&1; swp=np.where(b0!=b1,sw^3,sw)     # exchange of the central spins 0 and 1
for sig in itertools.product((1,2),repeat=9):
    if sig.count(1)<sig.count(2): continue            # rotation by pi gives the other half
    w=1.
    cols=[];r=[];c=[];v=[]
    for S,ds in cov.items():
        lab=tuple(0 if s else x for s,x in zip(S,sig))
        if lab.count(1)!=lab.count(2): continue
        j=len(cols); cols.append(ix[lab])
        for D in ds:
            vec={0:1.}
            for a,b in D:
                new={}
                for key,amp in vec.items():
                    for x,y,s in ((1,2,1),(2,1,-1)):
                        if a>=15 and sig[a-15]!=x: continue
                        if b>=15 and sig[b-15]!=y: continue
                        kk=key|((x-1)<<a if a<15 else 0)|((y-1)<<b if b<15 else 0); new[kk]=amp*s*q
                vec=new
            for key,amp in vec.items(): r.append(key);c.append(j);v.append(amp)
    if not cols: continue
    M=sp.csr_matrix((v,(r,c)),shape=(2**15,len(cols))); g=(M.T@M).toarray(); M2=M-M[swp]; m=(M.T@M2).toarray()/2
    I=np.ix_(cols,cols); rho[I]+=g; N[I]+=m
    if sig.count(1)!=sig.count(2):
        fl=[ix[tuple((0,2,1)[x] for x in labs[k])] for k in cols]; ph=np.array([(-1)**labs[k].count(2) for k in cols]); I=np.ix_(fl,fl); rho[I]+=g*np.outer(ph,ph); N[I]+=m*np.outer(ph,ph)
w=sl.eigvalsh(rho); print("form of the disc: least, greatest eigenvalue",w[0],w[-1],flush=True)
L=np.linalg.cholesky(rho); X=sl.solve_triangular(L,(N+N.T)/2,lower=True); X=sl.solve_triangular(L,X.T,lower=True); X=(X+X.T)/2
e=np.linalg.eigvalsh(X); print("singlet projection on a central bond over ALL boundary vectors: min %.6f max %.6f spread %.4f (one triangle alone: 0 to 1); max/min %.4g"%(e[0],e[-1],e[-1]-e[0],e[-1]/max(e[0],1e-300)))
# the other two bonds by the rotation of the disc about the central triangle
rot=lambda p:(-p[0]-p[1]+1,p[0]); re=lambda e:frozenset(rot(p) for p in e); lp=[legs.index(re(e)) for e in legs]
perm=[]; 
for l in labs:
    z=[0]*9
    for i in range(9): z[lp[i]]=l[i]
    perm.append(ix[tuple(z)])
perm=np.array(perm); print("rotation is a symmetry of the form:",np.abs(rho[np.ix_(perm,perm)]-rho).max()<1e-9)
N=(N+N.T)/2; N2=np.empty_like(N); N2[np.ix_(perm,perm)]=N; N3=np.empty_like(N); N3[np.ix_(perm,perm)]=N2
def ext(M):
    X=sl.solve_triangular(L,M,lower=True); X=sl.solve_triangular(L,X.T,lower=True); e=np.linalg.eigvalsh((X+X.T)/2); return e[0],e[-1]
Ph=(2/3)*(N+N2+N3); a=ext(rho-Ph); print("projection on total spin 3/2 of the central triangle: min %.6f max %.6f max/min %.4g"%(a[0],a[1],a[1]/a[0]))
best=0
for k in range(12):
    f=np.pi*k/12; # rank-one projections in the two-dimensional multiplicity space: P(f)=sum of c_i P_i with P_i at angles 0,60,120 degrees (doubled: 0,120,240)
    c=[(1+2*np.cos(2*f-2*np.pi*j/3))/3*1. for j in range(3)]; O=c[0]*N+c[1]*N2+c[2]*N3; a=ext(O); best=max(best,a[1]/max(a[0],1e-300)); print("  direction %.0f degrees: min %.5f max %.5f"%(15*k,a[0],a[1]))
print("comparison constant for the real rotation-invariant rank-one O, one ring of triangles away: %.4g"%best)
print("RESULT disc done MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
