# Program 2. The same quantities by a different certificate (gap lemma and Temple's inequality), in the Z basis.
# Trial vectors: floating point. Checks: exact 64-bit integers (sizes asserted below 2^62) and rational arithmetic.  usage: prog2.py CASE ..., CASE = name:g[:flow]; option --spoil
import sys, time, itertools
import numpy as np
from fractions import Fraction as Q
from math import isqrt
from concurrent.futures import ThreadPoolExecutor
pool=ThreadPoolExecutor(2)
def cluster(name):
    r=range; k=int(''.join(c for c in name if c.isdigit()) or 2); w=None
    if name.startswith('chain'): S={(i,) for i in r(-(k//2),k//2+1)}; z=(0,)
    elif name=='two': S={(0,0),(-1,0)}; z=(0,0)
    elif name=='plus5': S={(0,0),(1,0),(-1,0),(0,1),(0,-1)}; z=(0,0)
    elif name in('square9','square25'): m={9:1,25:2}[k]; S={(i,j) for i in r(-m,m+1) for j in r(-m,m+1)}; z=(0,0)
    elif name=='square21': S={(i,j) for i in r(-2,3) for j in r(-2,3) if not(abs(i)==2 and abs(j)==2)}; z=(0,0)
    elif name=='square16': S={(i,j) for i in r(-2,2) for j in r(-2,2)}; z=(-1,-1)
    elif name=='rect20': S={(i,j) for i in r(-2,2) for j in r(-2,3)}; z=(-1,0)
    elif name=='star7': S={(0,0,0)}|{tuple(s*(a==b) for a in r(3)) for b in r(3) for s in(1,-1)}; z=(0,0,0)
    elif name=='box18': S={(i,j,l) for i in r(-1,2) for j in r(-1,2) for l in r(-1,1)}; z=(0,0,0); w=(0,0,-1)
    elif name in('cube19','cube25'): S={(i,j,l) for i in r(-1,2) for j in r(-1,2) for l in r(-1,2)}; S-={p for p in S if 0 not in p} if k==19 else {(-1,-1,-1),(-1,1,1)}; z=(0,0,0)
    elif name=='ball25': S={(i,j,l) for i in r(-2,3) for j in r(-2,3) for l in r(-2,3) if abs(i)+abs(j)+abs(l)<=2}; z=(0,0,0)
    return S,z,w or (z[0]-1,)+z[1:]
def nn(p): return [tuple(c+s*(a==b) for a,c in enumerate(p)) for b in range(len(p)) for s in(1,-1)]
class Op: # y(t) = sum over masks m of x(t xor m), blockwise
    def __init__(s,masks,N): s.N=N; s.L=min(1<<14,N); j=np.arange(s.L); s.m=[(m&~(s.L-1),(j^(m&(s.L-1))) if m&(s.L-1) else None) for m in masks]
    def __call__(s,x):
        y=np.zeros_like(x)
        def run(k):
            for b in range(k,s.N,2*s.L):
                o=y[b:b+s.L]
                for hi,p in s.m: q=x[b^hi:(b^hi)+s.L]; o+= q if p is None else q[p]
        list(pool.map(run,(0,s.L) if s.N>s.L else (0,))); return y
def dot(a,b): # exact sum of a*b for int64 vectors with entries below 2^62 in absolute value: limbs of 21 bits, blocks of 2^16
    t=0; m=(1<<21)-1
    for k in range(0,len(a),1<<16):
        A=a[k:k+65536]; Bb=b[k:k+65536]; al=(A&m,(A>>21)&m,A>>42); bl=(Bb&m,(Bb>>21)&m,Bb>>42)
        t+=sum(int(np.dot(al[i],bl[j]))<<(21*(i+j)) for i in range(3) for j in range(3))
    return t
def root_up(x): # rational upper bound for the square root of a rational x >= 0
    return Q(isqrt((x.numerator<<160)//x.denominator)+1,1<<80)
def fcg(A,b,tol,itmax,proj=None): # conjugate gradients in single precision
    x=np.zeros_like(b); r=b.copy(); p=r.copy(); rr=r0=float(np.vdot(r,r)); 
    for _ in range(itmax):
        if rr<=tol*tol*r0 or rr==0: break
        q=A(p); 
        if proj is not None: q-=np.float32(np.vdot(proj,q))*proj
        a=np.float32(rr/float(np.vdot(p,q))); x+=a*p; r-=a*q; r2=float(np.vdot(r,r)); p*=np.float32(r2/rr); p+=r; rr=r2
    return x
def dec(x,k,up):
    v=x*10**k; m=-((-v.numerator)//v.denominator) if up else v.numerator//v.denominator; s='-' if m<0 else ''; m=abs(m); return f"{s}{m//10**k}.{m%10**k:0{k}d}"
def run(name,g,flow,spoil=False):
    t0=time.time(); g=Q(g); m=max(1,-(-1000//g.denominator)); num,den=g.numerator*m,g.denominator*m; S,z,w=cluster(name); P=sorted(S,key=lambda p:(sum(map(abs,p)),p),reverse=True); n=len(P); ix={p:i for i,p in enumerate(P)}
    bonds=[(ix[p],ix[q]) for p in P for q in nn(p) if q in ix and ix[p]<ix[q]]; nout=[sum(q not in S for q in nn(p)) for p in P]; N=1<<(n-1); gf=float(g); tag=f"P2 {name}@{gf:g}"
    # Z basis: site n-1 is up, sites 0..n-2 are the bits of t (bit 1 = down); the global flip gives the other half, with sign +1 (even) or -1 (odd)
    t=np.arange(N,dtype=np.uint32); spin=lambda i:(1-2*((t>>np.uint32(i))&1).astype(np.int8)) if i<n-1 else np.ones(N,np.int8)
    zz=np.zeros(N,np.int8)
    for a,b in bonds: zz+=spin(a)*spin(b)
    flips=Op([1<<i for i in range(n-1)],N)                                                  # flip of the last site: t -> complement of t, which is the reversed order
    def H(x,sg,sh=0.0): # (H - sh) x in floating point, sector sg
        y=flips(x); ty=x.dtype.type
        if sg>0: y+=x[::-1]
        else: y-=x[::-1]
        y*=ty(-gf)
        for b in range(0,N,1<<16): y[b:b+65536]-=(zz[b:b+65536].astype(x.dtype)+ty(sh))*x[b:b+65536]
        return y
    f=np.exp(zz*(0.55/gf)); f/=np.linalg.norm(f)
    for it in range(30):
        r=H(f,1); rho=float(f@r); r-=rho*f; nr=np.linalg.norm(r)
        if nr<3e-10: break
        if nr>0.2: # far from the ground vector: inverse iteration with a shift below the ground energy
            sg=rho-2*nr-0.2; r=None; f=fcg(lambda v:H(v,1,sg),f.astype(np.float32),1e-2,120).astype(np.float64); f/=np.linalg.norm(f); continue
        r/=nr; f4=f.astype(np.float32); r=r.astype(np.float32); x=fcg(lambda v:H(v,1,rho),r,1e-2 if nr>1e-3 else 1e-4,120,f4); f-=np.float32(nr)*x; f/=np.linalg.norm(f); del x,f4,r
    r=None
    # lower bound C/den for the lowest odd level, X basis: a state is the set of sites with X=-1, odd size, site n-1 by parity; all off-diagonal elements are <= 0
    pc=np.zeros(N,np.int8)
    for i in range(n-1): pc+=((t>>np.uint32(i))&1).astype(np.int8)
    pc+=((pc&1)^1); bm=[((1<<a)|(1<<b))&(N-1) for a,b in bonds]; XO=Op(bm,N); dg=(-gf*(n-2*pc.astype(np.float32))-rho).astype(np.float32)
    u=np.full(N,N**-0.5,np.float32); hx=lambda x:dg*x-XO(x)                                  # dg contains -rho
    for k in range(3): u=fcg(hx,u,1e-2,150); u/=np.linalg.norm(u); lo=float(np.vdot(u,hx(u)))  # estimate of (lowest odd level) - rho
    for back in (0.15,0.3,0.5,0.75):                                                          # solve (H - C/den) w = 1; then w > 0 and (H - C/den) w > 0 are checked exactly
        C=int(np.floor(den*(rho+lo*(1-back)))); sh=np.float32(C/den-rho); u=fcg(lambda x:hx(x)-sh*x,np.ones(N,np.float32),3e-5,600); wt=np.rint(np.multiply(u,2.0**30,dtype=np.float64)).astype(np.int64)
        if spoil: wt[N//3]=-wt[N//3]
        assert int(np.abs(wt).max())*(num*n+abs(C)+den*len(bonds))<2**62
        y=XO(wt); ok=bool(wt.min()>0) and all(((-num*(n-2*pc[b:b+65536].astype(np.int64))-C)*wt[b:b+65536]-den*y[b:b+65536]).min()>0 for b in range(0,N,1<<16)); del y
        if ok or spoil: break
    del u,dg,pc,wt
    if not ok: print(tag,'NOT CERTIFIED: no positive vector for the odd level',flush=True); return
    B=np.zeros(N,np.int16)
    for i in range(n): B+=nout[i]*spin(i).astype(np.int16)
    v=np.zeros(N)
    if flow:
        for it in range(6):
            r=H(v,-1); r-=rho*v; r*=-1; r+=B*f; nr=np.linalg.norm(r)
            if nr<3e-10: break
            r/=nr; r=r.astype(np.float32); v+=np.float32(nr)*fcg(lambda x:H(x,-1,rho),r,1e-5,300); r=None
    # ---------- exact part ----------
    top=den*len(bonds)+num*n; mx=max(np.abs(f).max(),np.abs(v).max(),(np.abs(B)*f).max()*den/top); sc=2.0**int(np.floor(np.log2(2.0**60/(top*mx))))
    a=np.rint(f*sc).astype(np.int64); vi=np.rint(v*sc).astype(np.int64) if flow else None; del f,v
    assert den*sum(nout)<=top
    assert top*max(int(np.abs(a).max()),int(np.abs(vi).max()) if flow else 0)<2**61
    def HI(x,sg,c=0): # den * (H x - c B a), exact
        y=flips(x); y+=x[::-1]*sg; y*=-num
        for b in range(0,N,1<<16): q=slice(b,b+65536); y[q]-=den*(zz[q].astype(np.int64)*x[q]+c*(B[q].astype(np.int64)*a[q]))
        return y
    y=HI(a,1); n2=dot(a,a); a1=dot(a,y); a2=dot(y,y); del y; R=Q(a1,den*n2); r2=Q(a2,den*den*n2)-R*R; c=Q(C,den); gap=c-R
    if gap<=0 or r2>=gap*gap: print(tag,'NOT CERTIFIED: gap',flush=True); return
    s=root_up(r2)/gap; e0=R-r2/gap                                                            # sine of the angle to the ground vector; E_0 in [e0,R]
    iz,iw=ix[z],ix[w]; X=lambda i:Op([1<<i],N)(a) if i<n-1 else a[::-1]
    xx=Q(dot(a,X(iz)),n2)+2*s; prs=[]
    for q in ([(1,)+(0,)*(len(z)-1)]+([(1,1)] if len(z)==2 else [])):
        p=tuple(i+j for i,j in zip(z,q))
        if p in ix: h=(spin(iz)*spin(ix[p]))*a; prs.append(max(Q(0),Q(dot(a,h),n2)-2*s)); del h
    out=f"{tag} E0 {float(R):.9f} - {float(R-e0):.1e} Eodd>= {float(c):.3f} angle<= {float(s):.1e} X<= {dec(xx,9,True)} "+' '.join('G>= '+dec(p,9,False) for p in prs)
    if flow:
        y=HI(vi,-1,1); assert int(np.abs(y).max())<2**62
        vv=dot(vi,vi); rv2=(Q(dot(y,y))-2*den*R*dot(y,vi)+(den*R)**2*vv)/(den*den*n2); nv=root_up(Q(vv,n2)); beta=sum(nout); r2s=root_up(Q(2))*s
        del y; dv=(beta*r2s+root_up(rv2)+(R-e0)*nv)/gap; en=r2s*(nv+dv)+dv; vi*=spin(iz)
        f0=2*(Q(dot(a,vi),n2)+en); l=X(iw)+a; f1=2*(Q(dot(l,vi),2*n2)+en)/(Q(dot(l,a),2*n2)-s); out+=f" flow<= {dec(f0,9,True)} flowcut<= {dec(f1,9,True)}"
    print(out,f"time {time.time()-t0:.0f}s",flush=True)
if __name__=='__main__':
    sp='--spoil' in sys.argv
    for q in sys.argv[1:]:
        if q[0]!='-': q=q.split(':'); run(q[0],q[1],len(q)>2,sp)
