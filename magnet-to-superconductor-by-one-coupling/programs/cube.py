# Ground states on the smallest torus in three dimensions, L = 2: 8 units, every neighbour pair counted twice, 6^8 states. Basis s,1,2,3,+,-.
# Energy of added pairs and of removed units against Theorem 5; correlations against Theorem 2. Floating point.
import os
for k in ("OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[k]="2"
import numpy as np, resource, time, itertools
bad=0
def check(name,cond,info=""):
    global bad; bad+=not cond; print(("ok   " if cond else "FAIL ")+name+(": "+info if info else ""),flush=True)
def end():
    import resource,sys; print("peak memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3))); print("ALL OK" if not bad else "FAILED"); sys.exit(bad>0)
ch=np.array([0,0,0,0,1,-1]); S=[(x,y,z) for x in(0,1) for y in(0,1) for z in(0,1)]
def setup(sites):
    k=len(sites); ed=[(i,j) for i in range(k) for j in range(i+1,k) if sum(a!=b for a,b in zip(sites[i],sites[j]))==1]
    Q=np.zeros((6,)*k,np.int8)
    for i in range(k): Q=Q+ch.reshape([6 if j==i else 1 for j in range(k)]).astype(np.int8)
    return k,ed,Q
def nn(v,i,j,V):   # sum_a V_a n_a(i) n_a(j) v
    o=np.zeros_like(v); a=np.moveaxis(v,(i,j),(0,1)); b=np.moveaxis(o,(i,j),(0,1))
    for c in range(1,4):
        if V[0]: b[c,c]+=V[0]*a[0,0]; b[0,0]+=V[0]*a[c,c]; b[c,0]+=V[0]*a[0,c]; b[0,c]+=V[0]*a[c,0]
    if V[1]:
        r=V[1]; b[4,5]+=r*a[0,0]; b[5,4]+=r*a[0,0]; b[0,0]+=r*(a[4,5]+a[5,4])
        for c in (4,5): b[c,0]+=r*a[0,c]; b[0,c]+=r*a[c,0]
    return o
def H(v,ed,V):
    o=np.zeros_like(v)
    for i,j in ed: o-=2*nn(v,i,j,V)
    return o
def ground(sites,V,q,vec=False,m=70):
    k,ed,Q=setup(sites); st=(Q==q).astype(float); st/=np.linalg.norm(st)
    def run(co=None):
        v=st.copy(); p=np.zeros_like(v); al=[];be=[0.]; acc=None if co is None else np.zeros_like(v); last=None
        for it in range(m if co is None else len(co)):
            if co is not None: acc+=co[it]*v
            w=H(v,ed,V)-be[-1]*p; x=float((w*v).sum()); w-=x*v; al.append(x); b=np.linalg.norm(w)
            if it%5==4 and co is None:
                e=np.linalg.eigvalsh(np.diag(al)+np.diag(be[1:],1)+np.diag(be[1:],-1))[0]
                if last is not None and abs(e-last)<1e-9: break
                last=e
            if b<1e-10: break
            be.append(b); p=v; v=w/b
        return al,be,acc
    al,be,_=run(); n=len(al); T=np.diag(al)+np.diag(be[1:n],1)+np.diag(be[1:n],-1); e,u=np.linalg.eigh(T)
    return (e[0],run(u[:,0])[2] if vec else None)
for Vs,Vc in ((1,.3),(1,.5),(1,.8),(1,.95)):
    E0,g=ground(S,(Vs,Vc),0,True); E1=ground(S,(Vs,Vc),1)[0]; E2=ground(S,(Vs,Vc),2)[0]; E7=ground(S[1:],(Vs,Vc),0)[0]; E6=ground(S[2:],(Vs,Vc),0)[0]
    sp=[float((g*nn(g,0,j,(1,0))).sum())/3 for j in range(1,8)]; pa=[float((g*nn(g,0,j,(0,1))).sum())/2 for j in range(1,8)]
    P=g*g; ax=tuple(range(1,8)); pr=P.sum(axis=ax); sq=pr[0]+pr[1]; d=[sum(S[j]) for j in range(1,8)]
    G=np.mean([x for x,k in zip(sp,d) if k==1]); Gw=np.mean([x for x,k in zip(pa,d) if k==1]); r=Vc/Vs
    ok=max(b-r**k*a for a,b,k in zip(sp,pa,d))
    y=3+2*r;B=7/9+r/9
    g1=sq+sum(a*(1 if S[j][0]==0 else -1) for j,a in zip(range(1,8),sp)); bound=.5*np.sqrt((3*(y-1)*G+B*1)/2)
    b=min(np.log(1/r),2); check("V_c/V_s = %.2f"%r,E0/8<=-3 and E1-E0>=b and E2-E0>=2*b and E7-E0>=3 and E6-E0>=6 and G>=Gw and G>=1/y and ok<1e-9 and g1<=bound,"energy per unit %.4f; one pair %.3f (bound %.3f), two pairs %.3f; one unit removed %.3f, two %.3f; neighbours: spin %.3f, pair %.3f; opposite corners: pair/spin %.4f (bound %.4f)"%(E0/8,E1-E0,b,E2-E0,E7-E0,E6-E0,G,Gw,pa[6]/sp[6],r**3))
    del g,P
end()
