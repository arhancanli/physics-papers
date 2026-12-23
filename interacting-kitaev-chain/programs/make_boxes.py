# How boxes.json was made (floating point; no part of the proof, the two checking programs do not trust it).  usage: make_boxes.py OUTPUT.json
import json, sys
import numpy as np
R=5; n=1<<(2*R+1); UNIT=1<<24; SL=1e-8; m=np.arange(n)
can=np.array([0]+[a//(a&-a) for a in range(1,n)]); reps=np.array([a for a in range(1,1<<(R+1)) if a&1 and bin(a).count('1')%2==0]); size=np.array([bin(a).count('1') for a in reps])
I,J=np.array([(a<<(R-i),j) for j,a in enumerate(reps) for i in range(R+1) if a>>i&1]).T; ss=(1<<(R-1))|(1<<(R+1))
def fwht(a):
    a=a.copy(); h=1
    while h<n: b=a.reshape(-1,2,h); x=b[:,0]+b[:,1]; y=b[:,0]-b[:,1]; b[:,0]=x; b[:,1]=y; h*=2
    return a
def parts(h,g,l,k):
    d=np.zeros(n); d[I]=-2*h[J]; cb=fwht(np.exp(fwht(d)))/n; c=cb-k*cb[m^ss]; f=np.bincount(can,weights=c,minlength=n); r=f[0]; f[0]=0; f[3]+=g; f[5]-=l; return cb,c,r,f
def solve(g,l,k,h):
    h=np.zeros(len(reps)) if h is None else h.copy()
    for _ in range(80):
        _,_,r,f=parts(h,g,l,k); st=f[reps]/(2*r*size); h+=st
        if not np.isfinite(h).all() or abs(h).max()>3: return None
        if abs(st).sum()<1e-9: break
    return np.rint(h*UNIT)/UNIT
def cert(h,g,l,k,dg,dl,dk):
    cb,c,r,f=parts(h,g,l,k); q=abs(c).sum()-abs(r); e=dk*abs(cb).sum()+SL; a=r-q-e; b=r+q+e; W=abs(f).sum()+dg+dl+e
    if a<=0: return None
    good=lambda y: y*a>=W+b*(np.exp(y)-1-y)+SL; y=np.log(1+a/b)
    if not good(y): return None
    lo,hi=0.,y
    for _ in range(40):
        z=(lo+hi)/2
        if good(z): hi=z
        else: lo=z
    y=round(hi*(1+1e-6)+1e-7,7); return (y,2*(a-b*(np.exp(y)-1))) if good(y) else None
def cover(reg,g0,g1,l0,l1,k0,k1,store,maxd,h=None,depth=0):
    if not reg(g0,g1,l0,l1): return True
    g,l,k=(g0+g1)/2,(l0+l1)/2,(k0+k1)/2; dg,dl,dk=(g1-g0)/2,(l1-l0)/2,(k1-k0)/2; h2=solve(g,l,k,h)
    if h2 is not None:
        z=cert(h2,g,l,k,dg,dl,dk)
        if z and z[1]>0: store.append([g,l,k,dg,dl,dk,z[0],z[1],[int(x) for x in np.rint(h2*UNIT)]]); return True
    if depth>=maxd: return False
    G=[(g0,g),(g,g1)]; L=[(l0,l),(l,l1)]; K=[(k0,k),(k,k1)] if dk>0 else [(k0,k1)]
    if dk>0 and depth%2 and dg<dk: G=[(g0,g1)]
    return all(cover(reg,*a,*b,*c,store,maxd,h2,depth+1) for a in G for b in L for c in K)
out={}
for name,reg,box,maxd in (('B1',lambda g0,g1,l0,l1:g0<.54+1.8*l1,(0,1,0,.15625,0,0),10),('B2',lambda g0,g1,l0,l1:g0<.5 and l0<.125,(0,.5,0,.125,-.03125,.03125),6)):
    st=[]; ok=cover(reg,*box,st,maxd); out[name]=st; print(name,ok,len(st),'boxes')
json.dump(out,open(sys.argv[1],'w')); print('RESULT make_boxes')
