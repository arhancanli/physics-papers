# insulating side. Tree expansion (orders up to nmax) for any graph, against exact diagonalisation; E(A)-E(0) against B^2 V. J=1.
import os; os.environ["OMP_NUM_THREADS"]="2"
import numpy as np, itertools, sys, time, resource, scipy.sparse as sp, scipy.sparse.linalg as sla
from collections import defaultdict
t0=time.time()
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>560: print("MEMORY STOP",m); raise SystemExit
    return m
def torus(L,k):       # Landau-type field, uniform B=2 pi k/L^2 mod 2 pi
    b=2*np.pi*k/L**2; B=[]
    for x in range(L):
        for y in range(L):
            i=x*L+y; B.append((i,((x+1)%L)*L+y,(-b*L*y if x==L-1 else 0.))); B.append((i,x*L+(y+1)%L,b*x))
    return L*L,B,b
def grid(a,c,b):
    B=[]
    for x in range(a):
        for y in range(c):
            i=x*c+y
            if x<a-1: B.append((i,i+c,0.))
            if y<c-1: B.append((i,i+1,b*x))
    return a*c,B,b
def tree(V,bonds,r,nmax):
    """g_n(m), sparse m as sorted tuples; returns E_n and absolute majorants, U=2r (J=1)"""
    U=2.*r; g={1:defaultdict(complex)}; ga={1:defaultdict(float)}
    for x,y,A in bonds:                    # -J cos(tx-ty-A): j(ex-ey)=(1/2)e^{-iA}
        for s in (1,-1):
            m=tuple(sorted(((x,s),(y,-s)))); g[1][m]+=(2/U)*.5*np.exp(-1j*s*A)/2; ga[1][m]+=(2/U)*.5/2
    En={};Ea={}
    for n in range(2,nmax+1):
        e=0;ea=0.
        for i in range(1,n):
            G,H,Ha=g[i],g[n-i],ga[n-i]
            for m,v in G.items():
                mm=tuple((x,-q) for x,q in m)
                if mm in H: w=sum(q*q for _,q in m); e+=w*v*H[mm]; ea+=w*ga[i][m]*Ha[mm]
        En[n]=-(U/2)*e; Ea[n]=(U/2)*ea
        if n==nmax: break
        new=defaultdict(complex);na=defaultdict(float)
        for i in range(1,n):
            sites=defaultdict(list)
            for m,v in g[n-i].items():
                d=dict(m)
                for x in d: sites[x].append((m,d,v,ga[n-i][m]))
            for m,v in g[i].items():
                va=ga[i][m]; seen=set(); dm=dict(m)
                for x in dm:
                    for m2,d2,v2,va2 in sites[x]:
                        if m2 in seen: continue
                        seen.add(m2); dot=sum(q*d2.get(z,0) for z,q in m)
                        if not dot: continue
                        t=dict(dm)
                        for z,q in m2:
                            t[z]=t.get(z,0)+q
                            if t[z]==0: del t[z]
                        if not t: continue
                        key=tuple(sorted(t.items())); w=sum(q*q for q in t.values())
                        new[key]-=dot*v*v2/w; na[key]+=abs(dot)*va*va2/w
        g[n]=new;ga[n]=na; mem()
    return En,Ea
def ed(V,bonds,r,c):
    U=2.*r; q=2*c+1; full=np.array(list(itertools.product(range(-c,c+1),repeat=V//2)),dtype=np.int8) if V<=8 else None
    # neutral sector, integer codes
    dims=q**V; code=[]; 
    pw=q**np.arange(V)
    for st in range(0,dims,2**20):
        z=np.arange(st,min(dims,st+2**20)); s=np.zeros(len(z),int); y=z.copy()
        for x in range(V): s+=y%q; y//=q
        code.append(z[s==c*V])
    code=np.concatenate(code); n=len(code); dig=lambda x:(code//pw[x])%q-c
    diag=sum(U/2*dig(x)**2. for x in range(V)); H=sp.diags(diag).tocsr().astype(complex); 
    for x,y,A in bonds:
        ok=np.nonzero((dig(x)<c)&(dig(y)>-c))[0]; j=np.searchsorted(code,code[ok]+pw[x]-pw[y])
        M=sp.csr_matrix((np.full(len(ok),-.5*np.exp(-1j*A)),(j,ok)),shape=(n,n)); H=H+M+M.conj().T; mem()
    v0=np.zeros(n,complex); v0[np.argmin(diag)]=1
    return sla.eigsh(H,k=1,which="SA",v0=v0+1e-3,tol=1e-12)[0][0],n
bad=False
def run(name,mk,V,rs,c,nmax,ks,deg,plaq,doed=True):
    global bad
    for r in rs:
        a=deg/r; E0=None; T0=None
        for k in ks:
            VV,B,b=mk(k); En,Ea=tree(VV,B,r,nmax); s=sum(En.values()); 
            e,n=ed(VV,B,r,c) if doed else (float("nan"),0)
            if T0 is None: T0,E0=s,e; bd=[Ea[q]/(r/4*VV*a**q*4.**(q-1)) for q in Ea]; bad|=max(bd)>1; print(f"{name} r {r} a=deg/r {a:.3f} dim {n}: E(0) ED {e:.9f} tree({nmax}) {s:.9f}; absolute sums/bound n=2..: {['%.1e'%x for x in bd]}",flush=True); continue
            K=2*r*sum(q**4*(4*a)**q for q in range(4,4000,2))/1024 if 4*a<1 else float("nan"); xl=0. if name.startswith("open") or 4*a>=1 else 2*r/16*(4*a)**round(V**.5)/(1-4*a)
            bb=abs((b+np.pi)%(2*np.pi)-np.pi); dE=e-E0; dT=s-T0; act=dE if doed else dT
            bad|=bool(act<-1e-9) or (4*a<1 and act>K*VV*bb*bb+xl*VV)
            print(f"   b {b:.4f}: dE ED {dE:.4e} tree {dT:.4e} | dE/(U b^2 V) {act/(2*r*b*b*VV):.3e} | dE/(plaquettes (1-cos b) J^4/U^3) {act/(plaq*(1-np.cos(b)))*(2*r)**3:.4f} | bound of the paper {K*VV*bb*bb+xl*VV:.3e}",flush=True)
sel=sys.argv[1]
if sel=="small":
    run("open 2x2",lambda b:grid(2,2,b),4,(4.,10.,20.),5,10,(0.,.3,1.5,3.),2,1)
    run("open 2x3",lambda b:grid(2,3,b),6,(6.,20.),3,8,(0.,.3,1.5),3,2)
    run("torus 3x3",lambda k:torus(3,k),9,(17.,),1,6,(0,1,2),4,9)
if sel=="t4":
    run("torus 4x4 (tree only)",lambda k:torus(4,k),16,(17.,),0,6,(0,1,2,4),4,16,doed=False)
print("RESULT insulator violation:",bad,"t %.0f rss %.0f MB"%(time.time()-t0,mem()))
