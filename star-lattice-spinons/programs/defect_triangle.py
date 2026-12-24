# Gram matrix of one triangle: normal labels (13) and odd labels with the reference spin (6), from explicit state vectors.
import numpy as np
def st(nq,pairs,free):
    # pairs: list of (x,y) singlets x->y; free: dict site->0/1
    import itertools
    v=np.zeros(2**nq)
    for bits in itertools.product([0,1],repeat=len(pairs)):
        occ=dict(free); amp=1.0
        for (x,y),b in zip(pairs,bits):
            occ[x]=b; occ[y]=1-b; amp*=(1 if b==0 else -1)/np.sqrt(2)
        v[sum(occ[k]<<k for k in range(nq))]+=amp
    return v
i=[0,1,2];o=[3,4,5];q=6
odd=[st(7,[(i[j],q)]+[(i[k],o[k]) for k in range(3) if k!=j],{o[j]:s}) for j in range(3) for s in (0,1)]
ev=[st(6,[(i[k],o[k]) for k in range(3)],{})]
for j in range(3):
    for s in range(4): ev.append(st(6,[(i[j],i[(j+1)%3]),(i[(j+2)%3],o[(j+2)%3])],{o[j]:s&1,o[(j+1)%3]:s>>1}))
for n,L in (("even",ev),("odd",odd)):
    M=np.array(L)@np.array(L).T; w=np.linalg.eigvalsh(M); print("RESULT",n,len(L),"eigenvalues",np.round(np.unique(np.round(w,6)),6))
print("expected even",(5-13**.5)/4,(5+13**.5)/4)
