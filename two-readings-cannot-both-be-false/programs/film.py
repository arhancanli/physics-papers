# random films in the plane: patches, strain (rotated axes), holes; contacts anywhere on the rim. Floating point.
import numpy as np; from common import *
rng=np.random.default_rng(5); n=48; one=np.ones((n,n)); ok=True
def film(kind):
    s=patches(rng,n,rng.uniform(.2,3)); a=one; t=0*one
    if kind=='strained': a=patches(rng,n,rng.uniform(.1,.6)).clip(1/3,3); t=np.pi*np.log(patches(rng,n,1))
    l1,l2=s*a,s/a; c,d=np.cos(t),np.sin(t); S=[l1*c*c+l2*d*d,l1*d*d+l2*c*c,(l1-l2)*c*d]; r=1/s
    if kind=='holes':
        h=np.zeros((n,n),bool)
        for _ in range(rng.integers(1,6)): x,y=rng.integers(3,n-12,2); w,u=rng.integers(1,9,2); h[x:x+w,y:y+u]=1
        for q in S: q[h]*=1e-9
        r=np.where(h,np.nan,r)
    return S,np.nanmin(r),np.nanmax(r),np.nanmean(r)
def contacts(g):
    b=rim(g); L=len(b)
    while 1:
        p=np.sort(rng.integers(0,L,4))
        if min(np.diff(np.append(p,p[0]+L)))>=n//4: return list(b[p])
A,g=square(one,one,0*one); c=[g[0,0],g[n,0],g[n,n],g[0,n]]; u=readings(A,c); print('uniform film, contacts at the corners: sum %.5f, reading %.5f (ln2/pi = %.5f)'%(total(*u,1),u[0],LN2PI))
bad={'mean instead of smallest r':0,'contacts 2 and 3 exchanged':0,'contact 3 inside the film':0}; N=0
for kind in ('patches','strained','holes'):
    hi=0;lo=9;big=9;small=9
    for _ in range(150):
        S,rmin,rmax,rm=film(kind); A,g=square(*S); c=contacts(g); R=readings(A,c); hi=max(hi,total(*R,rmin)); big=min(big,max(R)/rmin); small=min(small,min(R)/rmin); N+=1
        if kind!='holes': lo=min(lo,total(*R,rmax))
        bad['mean instead of smallest r']+=total(*R,rm)>1.005
        q=readings(A,[c[0],c[2],c[1],c[3]]); bad['contacts 2 and 3 exchanged']+=total(*q,rmin)>1.005
        q=readings(A,[c[0],c[1],g[n//2,n//2],c[3]]); bad['contact 3 inside the film']+=total(*q,rmin)>1.005
    ok&=hi<1.003 and lo>.997 and big>LN2PI-.001 and small>0
    print('%-9s 150 films: largest sum with the smallest r %.4f (<= 1), smallest sum with the largest r %s, smallest single reading %.1e r_min, smallest larger reading %.4f r_min (>= .2206)'%(kind,hi,'%.4f (>= 1)'%lo if lo<9 else 'not claimed',small,big))
for k,v in bad.items(): print('control that must fail,',k+':',v,'of',N,'violate'); ok&=v>0
print('film.py','PASSED' if ok else 'FAILED')
