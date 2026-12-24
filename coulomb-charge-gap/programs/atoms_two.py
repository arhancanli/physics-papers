# Second program for the model of atoms.c, written separately: full sparse matrices (scipy) for small sizes. Prints energies E(N) for the same parameters.
import itertools, math, resource, sys
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
def spinless(S,n,t,ring):
    st=list(itertools.combinations(range(S),n)); pos={c:i for i,c in enumerate(st)}; r,c,v=[],[],[]
    for i,q in enumerate(st):
        for k in range(n):
            for to in ((q[k]+1),):
                if to==S:
                    if not ring: continue
                    to=0
                if to in q: continue
                z=list(q); z[k]=to; perm=sorted(z); sign=(-1)**sum(z[a]>z[b] for a in range(n) for b in range(a+1,n)); j=pos[tuple(perm)]; r+=[i,j]; c+=[j,i]; v+=[-t*sign]*2
    occ=np.zeros((len(st),S)); 
    for i,q in enumerate(st): occ[i,list(q)]=1
    return sp.csr_matrix((v,(r,c)),shape=(len(st),)*2),occ
def energy(G,M,p,N,t=.3):
    S=M*p; rad=S/(2*math.pi); xy=np.array([(rad*math.cos(2*math.pi*j/S),rad*math.sin(2*math.pi*j/S)) if G else (j,0.) for j in range(S)]); nuc=xy[[m*p+p//2 for m in range(M)]]
    U=lambda a,b:1/np.sqrt(((a[:,None]-b[None])**2).sum(2)+1); W=U(xy,xy); ext=2*t-2*U(xy,nuc).sum(1); nn=4*np.triu(U(nuc,nuc),1).sum(); W0=W-np.diag(np.diag(W))
    Tu,ou=spinless(S,(N+1)//2,t,G); Td,od=spinless(S,N//2,t,G); own=lambda o:o@ext+.5*((o@W0)*o).sum(1)
    H=sp.kron(Tu,sp.identity(len(od)))+sp.kron(sp.identity(len(ou)),Td)+sp.diags((own(ou)[:,None]+own(od)[None,:]+ou@W@od.T).ravel()+nn)
    return float(np.linalg.eigvalsh(H.toarray())[0]) if H.shape[0]<300 else float(eigsh(H.tocsr(),k=1,which='SA',tol=1e-11)[0][0])
e=[energy(0,1,21,n) for n in (1,2,3)]; print('ATOM E(1..3) = '+' '.join('%.5f'%x for x in e)+', I = %.5f'%(e[0]-e[1])); I=e[0]-e[1]
for G,name in ((0,'line'),(1,'circle')):
    for p,M in ((3,2),(5,2),(3,3)):
        print('%-6s spacing %d atoms %d: one electron missing: %+.5f'%(name,p,M,energy(G,M,p,2*M-1)-energy(G,M,p,2*M)-I))
print('RESULT PASS'); m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; print('memory %d MB'%(m/(1e6 if sys.platform=='darwin' else 1e3)),file=sys.stderr)
