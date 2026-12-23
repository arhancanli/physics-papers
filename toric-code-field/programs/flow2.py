# Program 2. The same flows by a different certificate (Certificate 2 of the paper: two-particle lemma and Temple's inequality), in the Z basis, units h = 1.
# Trial vectors: floating point. Checks: exact 64-bit integers (sizes asserted below 2^62) and rational arithmetic. Memory for 25 sites: about 0.55 GB.
# usage: flow2.py CASE ...,  CASE = name:g:a[,a2,...] with g = J/h and the shifts a; options --spoil (one weight negative), --drop (one bond missing)
import sys, time, os, tempfile, mmap
import numpy as np
from fractions import Fraction as Q
from math import isqrt
from concurrent.futures import ThreadPoolExecutor
pool=ThreadPoolExecutor(2); BL=1<<16
def big(N,dt): dt=np.dtype(dt); return np.frombuffer(mmap.mmap(-1,N*dt.itemsize),dtype=dt) # zeros; the memory goes back to the system as soon as the array is dropped
def conv(x,dt): # copy of x with another type, blockwise
    y=big(len(x),dt)
    for b in range(0,len(x),BL): y[b:b+BL]=x[b:b+BL]
    return y
def cluster(name):
    r=range
    if name=='two': return {(0,0),(-1,0)}
    if name=='plus5': return {(0,0),(1,0),(-1,0),(0,1),(0,-1)}
    if name=='square9': return {(i,j) for i in r(-1,2) for j in r(-1,2)}
    S={(i,j) for i in r(-2,3) for j in r(-2,3)}
    return S if name=='square25' else {p for p in S if not(abs(p[0])==2 and abs(p[1])==2)} if name=='square21' else None
def nn(p): return [(p[0]+1,p[1]),(p[0]-1,p[1]),(p[0],p[1]+1),(p[0],p[1]-1)]
class Op: # y(t) = sum over masks m of x(t xor m), blockwise
    def __init__(s,masks,N): s.N=N; s.L=min(1<<14,N); j=np.arange(s.L); s.m=[(m&~(s.L-1),(j^(m&(s.L-1))) if m&(s.L-1) else None) for m in masks]
    def __call__(s,x):
        y=big(s.N,x.dtype)
        def run(k):
            for b in range(k,s.N,2*s.L):
                o=y[b:b+s.L]
                for hi,p in s.m: q=x[b^hi:(b^hi)+s.L]; o+= q if p is None else q[p]
        list(pool.map(run,(0,s.L) if s.N>s.L else (0,))); return y
def dot(a,b): # exact sum of a*b for int64 vectors with entries below 2^62 in absolute value: limbs of 21 bits, blocks of 2^16
    t=0; m=(1<<21)-1
    for k in range(0,len(a),BL):
        A=a[k:k+BL]; Bb=b[k:k+BL]; al=(A&m,(A>>21)&m,A>>42); bl=(Bb&m,(Bb>>21)&m,Bb>>42)
        t+=sum(int(np.dot(al[i],bl[j]))<<(21*(i+j)) for i in range(3) for j in range(3))
    return t
def axpy(y,a,x): # y += a x in blocks, no large temporary array
    for b in range(0,len(y),BL): y[b:b+BL]+=y.dtype.type(a)*x[b:b+BL]
def root_up(x): return Q(isqrt((x.numerator<<160)//x.denominator)+1,1<<80) # rational upper bound for the square root of a rational x >= 0
def fcg(A,r,tol,itmax,proj=None): # conjugate gradients in single precision; r is destroyed
    x=big(len(r),r.dtype); p=conv(r,r.dtype); rr=r0=float(np.vdot(r,r))
    for _ in range(itmax):
        if rr<=tol*tol*r0 or rr==0: break
        q=A(p)
        if proj is not None: axpy(q,-float(np.vdot(proj,q)),proj)
        pq=float(np.vdot(p,q))
        if not pq>0: break # breakdown in single precision: keep x; the exact part decides
        a=rr/pq; axpy(x,a,p); axpy(r,-a,q); del q; r2=float(np.vdot(r,r)); p*=np.float32(r2/rr); p+=r; rr=r2
    return x
def dec(x,k,up):
    v=x*10**k; m=-((-v.numerator)//v.denominator) if up else v.numerator//v.denominator; s='-' if m<0 else ''; m=abs(m); return f"{s}{m//10**k}.{m%10**k:0{k}d}"
def run(name,g,shifts,spoil=False,drop=False):
    t0=time.time(); tag=f"P2 {name}@{g}"; g=Q(g); shifts=[Q(a) for a in shifts]; m=max(1,-(-1000//g.denominator)); num,den=g.numerator*m,g.denominator*m
    S=cluster(name); P=sorted(S,key=lambda p:(sum(map(abs,p)),p),reverse=True); n=len(P); ix={p:i for i,p in enumerate(P)}; iz,iw=ix[0,0],ix[-1,0]
    bonds=[(ix[p],ix[q]) for p in P for q in nn(p) if q in ix and ix[p]<ix[q]]; nout=[sum(q not in S for q in nn(p)) for p in P]
    if drop: bonds.pop()
    if 2*len(bonds)+sum(nout)!=4*n: print(tag,f'NOT CERTIFIED: geometry, 2 x {len(bonds)} bonds + {sum(nout)} outer neighbours is not 4 x {n}',flush=True); return
    N=1<<(n-1); gf=float(g); blk=[(b,min(b+BL,N)) for b in range(0,N,BL)]
    # Z basis: site n-1 is up, sites 0..n-2 are the bits of t (bit 1 = down); the global flip gives the other half, with sign +1 (even) or -1 (odd)
    def spin(i,b,e): return (1-2*((np.arange(b,e)>>i)&1)).astype(np.int8) if i<n-1 else np.ones(e-b,np.int8)
    zz=big(N,np.int8); B=big(N,np.int8); pc=big(N,np.int8)
    for b,e in blk:
        s=[spin(i,b,e) for i in range(n)]
        for i,j in bonds: zz[b:e]+=s[i]*s[j]
        for i in range(n): B[b:e]+=nout[i]*s[i]
        for i in range(n-1): pc[b:e]+=(s[i]<0)
    for b,e in blk: pc[b:e]+=((pc[b:e]&1)^1)
    flips=Op([1<<i for i in range(n-1)],N) # flip of the last site: t -> complement of t, which is the reversed order; pc: X basis, number of sites with X = -1, odd
    def H(x,sg,sh=0.0): # (H - sh) x in floating point, sector sg
        y=flips(x); ty=x.dtype.type; rv=x[::-1]
        for b,e in blk: o=y[b:e]; o+=ty(sg)*rv[b:e]; o*=ty(-gf); o-=(zz[b:e].astype(x.dtype)+ty(sh))*x[b:e]
        return y
    f=big(N,np.float64)
    for b,e in blk: f[b:e]=np.exp(zz[b:e]*(0.55/gf))
    f/=np.linalg.norm(f)
    for it in range(30):
        r=H(f,1); rho=float(f@r); axpy(r,-rho,f); nr=np.linalg.norm(r)
        if nr<3e-10: break
        if nr>0.2: # far from the ground vector: inverse iteration with a shift below the ground energy
            sg=rho-2*nr-0.2; r=None; x=conv(f,np.float32); f=None; x=fcg(lambda v:H(v,1,sg),x,1e-2,120); f=conv(x,np.float64); x=None; f/=np.linalg.norm(f); continue
        r/=nr; r4=conv(r,np.float32); r=None; f4=conv(f,np.float32); x=fcg(lambda v:H(v,1,rho),r4,1e-2 if nr>1e-3 else 1e-4,120,f4); axpy(f,-nr,x); f/=np.linalg.norm(f); x=f4=r4=None
    r=x=None
    # lower bound C/den for the lowest odd level, X basis: a state is the set of sites with X=-1, odd size, site n-1 by parity; all off-diagonal elements are <= 0
    XO=Op([((1<<a)|(1<<b))&(N-1) for a,b in bonds],N); dg=(-gf*(n-2*np.arange(n+1))-rho).astype(np.float32) # dg contains -rho
    def hx(x,sh=0.0):
        y=XO(x)
        for b,e in blk: y[b:e]=(dg[pc[b:e]]-np.float32(sh))*x[b:e]-y[b:e]
        return y
    u=big(N,np.float32)
    for b,e in blk: u[b:e]=(pc[b:e]==1)                                                       # start: one site with X = -1
    for k in range(3): u=fcg(hx,u,1e-2,150); u/=np.linalg.norm(u); lo=float(np.vdot(u,hx(u)))  # estimate of (lowest odd level) - rho
    amax=float(max(shifts)); ok=False
    for back in ([(1-amax/lo)/3] if 0.8*lo<amax<lo else [])+[0.15,0.3,0.5,0.75]:              # solve (H - C/den) w = 1; then w > 0 and (H - C/den) w > 0 are checked exactly
        C=int(np.floor(den*(rho+lo*(1-back)))); u=big(N,np.float32); u+=1; u=fcg(lambda x:hx(x,C/den-rho),u,3e-5,600); wt=big(N,np.int64)
        for b,e in blk: wt[b:e]=np.rint(u[b:e].astype(np.float64)*2.0**30)
        u=None
        if spoil: wt[N//3]=-wt[N//3]
        assert int(max(wt.max(),-wt.min()))*(num*n+abs(C)+den*len(bonds))<2**62
        y=XO(wt); ok=bool(wt.min()>0) and all(((-num*(n-2*pc[b:e].astype(np.int64))-C)*wt[b:e]-den*y[b:e]).min()>0 for b,e in blk); del y,wt
        if ok or spoil: break
    del pc
    if not ok: print(tag,'NOT CERTIFIED: no positive vector for the odd level',flush=True); return
    # ---------- exact part ----------
    top=den*len(bonds)+num*n; assert den*sum(nout)<=top
    def integer(v): # v -> integers with a power of 2 as scale, in place
        mx=max(max(-v.min(),v.max()),1e-300); sc=2.0**int(np.floor(np.log2(2.0**59/(top*mx)))); w=big(N,np.int64)
        for b,e in blk: w[b:e]=np.rint(v[b:e]*sc)
        assert top*int(max(w.max(),-w.min()))<2**61; return w,sc
    def HI(x,sg): # den * (H x), exact
        y=flips(x); rv=x[::-1]
        for b,e in blk:
            o=y[b:e]; o+=sg*rv[b:e]; o*=-num; o-=den*(zz[b:e].astype(np.int64)*x[b:e])
        return y
    a,scf=integer(f); del f; y=HI(a,1); n2=dot(a,a); a1=dot(a,y); a2=dot(y,y); del y; R=Q(a1,den*n2); r2=Q(a2,den*den*n2)-R*R; c=Q(C,den); gap=c-R
    if gap<=0 or r2>=gap*gap: print(tag,'NOT CERTIFIED: gap',flush=True); return
    s=root_up(r2)/gap; e0=R-r2/gap                                                            # sine of the angle to the ground vector; E_0 in [e0,R]
    X=Op([1<<iw],N)(a) if iw<n-1 else conv(a[::-1],np.int64); X+=a; pw=dot(X,a); del X                # 2 <P_w0>, unnormalised
    head=f"{tag} E0 {float(R):.9f} - {float(R-e0):.1e} Eodd-E0>= {float(gap):.3f} angle<= {float(s):.1e}"; tmp=tempfile.TemporaryFile(dir=os.environ.get('OUT') or None)
    for sh in shifts:
        if gap<=sh: print(tag,f"a={float(sh):g} NOT CERTIFIED: the shift a is not below the bound {float(gap):.3f} for the odd level",flush=True); continue
        af=float(sh); v=big(N,np.float64)
        for it in range(6): # solve (H - rho - a) v = B f, with f = a/scf
            r=H(v,-1,rho+af)
            for b,e in blk: r[b:e]=B[b:e]*(a[b:e]/scf)-r[b:e]
            nr=np.linalg.norm(r)
            if nr<3e-10: break
            r/=nr; r4=conv(r,np.float32); r=None; tmp.seek(0); tmp.write(memoryview(a).cast('B')); a=None # the integers wait on the disk while the solver runs
            x=fcg(lambda x:H(x,-1,rho+af),r4,1e-5,400); r4=None; axpy(v,nr,x); x=None; tmp.seek(0); a=big(N,np.int64); tmp.readinto(memoryview(a).cast('B'))
        r=None
        mv=float(max(v.max(),-v.min())); Fv=1                                                 # v is stored as Fv * (integer vector) in the scale of a
        while top*mv*scf/Fv>=2.0**60: Fv*=2
        for b,e in blk: v[b:e]=np.rint(v[b:e]*(scf/Fv))
        vi=conv(v,np.int64); del v; y=HI(vi,-1); assert int(max(y.max(),-y.min()))<2**62 and top*int(max(vi.max(),-vi.min()))<2**61
        da=den*(R+sh); vv=dot(vi,vi); dB=lambda u: sum(dot(u[b:e],B[b:e].astype(np.int64)*a[b:e]) for b,e in blk) # <u, B a>
        rv2=(Fv*Fv*(Q(dot(y,y))-2*da*dot(y,vi)+da*da*vv)-2*Fv*den*(dB(y)-da*dB(vi))+den*den*sum(dot(q,q) for b,e in blk for q in [B[b:e].astype(np.int64)*a[b:e]]))/(den*den*n2); del y; nv=root_up(Q(Fv*Fv*vv,n2)); r2s=root_up(Q(2))*s
        dv=(sum(nout)*r2s+root_up(rv2)+(R-e0)*nv)/(gap-sh); en=r2s*(nv+dv)+dv
        for b,e in blk: vi[b:e]*=spin(iz,b,e)
        f0=2*(Q(Fv*dot(a,vi),n2)+en); l=Op([1<<iw],N)(a) if iw<n-1 else conv(a[::-1],np.int64); l+=a; f1=2*(Q(Fv*dot(l,vi),2*n2)+en)/(Q(pw,2*n2)-s); del l,vi
        print(f"{head} a={dec(sh,4,False)} flow<= {dec(f0,9,True)} flowcut<= {dec(f1,9,True)}",f"BELOW 1, gap 2a/J >= {dec(2*sh/g,6,False)}" if f1<1 else 'NOT BELOW 1',f"time {time.time()-t0:.0f}s",flush=True)
if __name__=='__main__':
    for q in sys.argv[1:]:
        if q[0]!='-': q=q.split(':'); run(q[0],q[1],q[2].split(','),'--spoil' in sys.argv,'--drop' in sys.argv)
