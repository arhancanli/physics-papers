# Integer multiples of a field, Z_2 fields, cut and mirror, on small open slabs. Floating point; no part of a proof.
import numpy as np, itertools, sys, time, resource
import scipy.sparse as sp, scipy.sparse.linalg as sla
rng=np.random.default_rng(20270102); t0=time.time(); bad=0; notes=[]
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>280: print("memory limit",m); sys.exit(3)
    return m
def say(name,ok,txt):
    global bad
    bad+= (not ok); print(("PASS " if ok else "FAIL ")+name+": "+txt,flush=True)
# ---- graph: n layers open, rings of length L in directions 2 (and 3 if d=3)
def slab(n,L,d,torus=False):
    dims=[n]+[L]*(d-1); idx={c:i for i,c in enumerate(itertools.product(*[range(k) for k in dims]))}
    B=[]
    for c,i in idx.items():
        for e in range(d):
            c2=list(c); c2[e]+=1
            if c2[e]==dims[e]:
                if e==0 and not torus: continue
                c2[e]=0
            j=idx[tuple(c2)]
            if j!=i: B.append((j,i,e,c))   # T = e^{iA} S_j^* S_i : particle from i to j
    return idx,B
class Sys:
    def __init__(s,V,B,Ms=None):
        s.V,s.B=V,B
        st=np.arange(2**V,dtype=np.int64); cnt=np.array([bin(x).count('1') for x in range(2**V)]) if V<=12 else None
        if cnt is None:
            cnt=np.zeros(2**V,dtype=np.int8)
            for k in range(V): cnt+=((st>>k)&1).astype(np.int8)
        s.sec={}
        for M in (range(V+1) if Ms is None else Ms):
            b=st[cnt==M]; pos=np.full(2**V,-1,dtype=np.int32); pos[b]=np.arange(len(b)); rows=[];cols=[];bd=[]
            for k,(j,i,e,c) in enumerate(B):
                m=((b>>i)&1==1)&((b>>j)&1==0); f=b[m]; rows.append(pos[f^(1<<i)^(1<<j)]); cols.append(pos[f]); bd.append(np.full(len(f),k,dtype=np.int32))
            s.sec[M]=(b,np.concatenate(rows),np.concatenate(cols),np.concatenate(bd))
    def H(s,M,A):
        b,r,c,k=s.sec[M]; v=-np.exp(1j*np.asarray(A)[k]); D=len(b)
        h=sp.csr_matrix((v,(r,c)),shape=(D,D)); return h+h.conj().T
    def E(s,M,A,vec=False):
        h=s.H(M,A); D=h.shape[0]
        if D<=400:
            w,u=np.linalg.eigh(h.toarray()); return (w[0],u[:,0]) if vec else w[0]
        w,u=sla.eigsh(h,k=1,which='SA',tol=1e-11); mem(); return (w[0],u[:,0]) if vec else w[0]
    def Emu(s,mu,A): return min(s.E(M,A)-mu*M for M in s.sec)
def slopes(s):
    z=np.zeros(len(s.B)); return {M:s.E(M,z) for M in s.sec}
# 1. Lemma 3: integer multiples on open slabs, fixed number and fixed chemical potential
idx,B=slab(2,4,2); S8=Sys(8,B); nb=len(B); z=np.zeros(nb); E0=slopes(S8)
conv=min(E0[M+1]+E0[M-1]-2*E0[M] for M in range(1,8)); say("convexity of E_M on the slab 2x4",conv>-1e-9,f"smallest second difference {conv:.4f}")
worst=9; worstmu=9; half=9; chg=0
for it in range(150):
    A=rng.uniform(-np.pi,np.pi,nb)*rng.choice([.1,.5,1]); k=int(rng.choice([2,3,4,5])); M=int(rng.integers(1,8))
    worst=min(worst,k*k*(S8.E(M,A)-E0[M])-(S8.E(M,k*A)-E0[M]))
    mu=rng.uniform(-3,3); e0=[E0[m]-mu*m for m in range(9)]; eA=[S8.E(m,A)-mu*m for m in range(9)]; ek=[S8.E(m,k*A)-mu*m for m in range(9)]
    chg+= len({int(np.argmin(e0)),int(np.argmin(eA)),int(np.argmin(ek))})>1
    worstmu=min(worstmu,k*k*(min(eA)-min(e0))-(min(ek)-min(e0)))
say("Lemma 3, D(kA)<=k^2 D(A), fixed number",worst>-1e-8,f"150 random fields, smallest margin {worst:.2e}")
say("the same at fixed mu",worstmu>-1e-8,f"smallest margin {worstmu:.2e}; best particle number changed in {chg} of 150 cases")
ring=np.array([2*np.pi/4 if e==1 else 0. for (_,_,e,_) in B]); m=2.25*(S8.E(4,ring)-E0[4])-(S8.E(4,1.5*ring)-E0[4])
say("control k=3/2 must fail",m<-1e-3,f"margin {m:.4f}")
# control: two bonds with different phases between the same sites
dbl=[(1,0,0,0),(1,0,0,0)]; Sd=Sys(2,dbl); Ed=Sd.E(1,[0,0]); w=min(4*(Sd.E(1,[a,-a])-Ed)-(Sd.E(1,[2*a,-2*a])-Ed) for a in np.linspace(0,np.pi,41))
w3=min(4*(Sd.E(1,[a,b])-Ed)-(Sd.E(1,[2*a,2*b])-Ed) for a in np.linspace(0,np.pi,21) for b in np.linspace(-np.pi,np.pi,21))
print(f"note double bond (outside the hypothesis): smallest margins {w:.3f} {w3:.3f}")
# control: free fermions on a ring of 4 with 2 particles: the sign hypothesis w>=0 is needed
def ferm(phi,L,N):
    e=np.sort(-2*np.cos((2*np.pi*np.arange(L)+phi)/L)); return e[:N].sum()
f=min(4*(ferm(p,4,2)-ferm(0,4,2))-(ferm(2*p,4,2)-ferm(0,4,2)) for p in np.linspace(0,2*np.pi,101)); say("control fermions with signs must fail",f<-1e-3 or ferm(np.pi,4,2)<ferm(0,4,2)-1e-6,f"margin {f:.3f}, E(pi)-E(0) = {ferm(np.pi,4,2)-ferm(0,4,2):.3f}")
# 2. Lemma 5: Z_2 fields: min over u of E(A+omega_u) - E(0) >= D_mu(2A)/4
tree=[]; comp=list(range(8))
for k,(j,i,e,c) in enumerate(B):
    if comp[i]!=comp[j]: tree.append(k); a,b_=comp[i],comp[j]; comp=[a if x==b_ else x for x in comp]
free=[k for k in range(nb) if k not in tree]; w4=9; w1=9
for it in range(6):
    A=rng.uniform(-1,1,nb)*[.3,1,2][it%3]; M=int(rng.integers(2,7)); mu=E0[M]-E0[M-1]
    lo=9
    for u in itertools.product([0,np.pi],repeat=len(free)):
        o=np.zeros(nb); o[free]=u; lo=min(lo,S8.E(M,A+o))
    Dm=S8.Emu(mu,2*A)-S8.Emu(mu,z); w4=min(w4,lo-E0[M]-Dm/4); w1=min(w1,lo-E0[M]-Dm)
say("Lemma 5, Z_2 fields: price >= D_mu(2A)/4",w4>-1e-8,f"all {2**len(free)} classes, 6 fields, margin {w4:.4f}"); say("control factor 1 in the place of 1/4 must fail",w1<-1e-3,f"{w1:.4f}")
# 3. Cut and mirror: 2 D_S(A) >= D_T(A^r) - (crossing bonds), strong fields too
idT,BT=slab(4,4,2,torus=True); T16=Sys(16,BT,[8]); iS={c:i for c,i in idx.items()}; kS={(e,c):k for k,(_,_,e,c) in enumerate(B)}
ET=T16.E(8,np.zeros(len(BT))); wm=9; raw=9
for it in range(10):
    A=rng.uniform(-np.pi,np.pi,nb)*rng.choice([.2,1]); Ar=np.zeros(len(BT))
    for k,(j,i,e,c) in enumerate(BT):
        x=c[0]
        if e==1: Ar[k]=A[kS[(1,(x if x<2 else 3-x,c[1]))]]
        elif x==0: Ar[k]=A[kS[(0,(0,c[1]))]]
        elif x==2: Ar[k]=-A[kS[(0,(0,c[1]))]]
    dT=T16.E(8,Ar)-ET; dS=min(S8.E(M,A) for M in range(9))-min(E0.values()); wm=min(wm,2*dS-dT+8); raw=min(raw,2*dS-dT)
say("cut and mirror 2x4 -> 4x4",wm>-1e-8,f"10 fields up to pi, margin with the error 8: {wm:.3f}, without it {raw:.3f}")
mem(); print(f"time {time.time()-t0:.0f} s, peak {mem():.0f} MB"); print("RESULT: FAILED" if bad else "RESULT: all passed"); sys.exit(1 if bad else 0)
