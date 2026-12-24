"""Norms of the parts of the stored flow in the Fourier modes (l,n) = (1,0) and (0,1); floating point (closed sums of a few hundred terms)."""
from base import *
yf,wf=gauss(60);F=prof(50,yf);tot={}
for ty in (0,1):
    for (l,n) in sorted({k[1:3] for k in SOL if k[0]==ty}):
        js=[k[3] for k in SOL if k[:3]==(ty,l,n)]
        for p in (0,1):
            a=np.array([j for j in js if j%2==p])
            if len(a): x=np.array([SOL[(ty,l,n,int(j))] for j in a]);tot[(l,n)]=tot.get((l,n),0.)+x@gramT(ty,a,l,n,F,wf)@x
s=math.sqrt(sum(tot.values()));print('RESULT flow |u_h| %.9f, part in the modes (1,0): %.6f, (0,1): %.6f, (0,0): %.6f ; wall shear stress %.6f'%(s,*[math.sqrt(tot[k]) for k in ((1,0),(0,1),(0,0))],1+s*s/2))
