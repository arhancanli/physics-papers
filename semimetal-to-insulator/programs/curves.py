# Tests of the proof of Lemma 3.1, step by step (own representation, shares no code with spectra.py): regrouping of all histories by their two open curves (integers, exact),
# Hoelder step, sum over one curve; stiffness of rings with doped controls.   usage: python3 curves.py
import numpy as np, itertools, random, resource, sys
from collections import defaultdict
rnd=random.Random(7); BAD=[]
def need(c,what):
    if not c: BAD.append(what); print('   FAILED:',what)
def cr(m,k): return None if m>>k&1 else (m|1<<k,-1 if bin(m&((1<<k)-1)).count('1')&1 else 1)
def an(m,k): return None if not m>>k&1 else (m^1<<k,-1 if bin(m&((1<<k)-1)).count('1')&1 else 1)
def mat(V,terms):                       # sum of coeff * product of (kind,mode), rightmost acts first
    M=np.zeros((4**V,4**V))
    for co,ops in terms:
        for m in range(4**V):
            z,s=m,co
            for kind,k in reversed(ops):
                r=(cr if kind=='+' else an)(z,k)
                if r is None: break
                z,s=r[0],s*r[1]
            else: M[z,m]+=s
    return M
hopT=lambda V,x,y: mat(V,[(1,(('+',2*a+s),('-',2*b+s))) for a,b in ((x,y),(y,x)) for s in (0,1)])     # + c*c + h.c.  (= -T for t=1)
pairP=lambda V,x,y: mat(V,[(1,(('+',2*x),('+',2*y+1))),(-1,(('+',2*x+1),('+',2*y)))])
charge=lambda V: np.array([[(m>>2*x&1)+(m>>2*x+1&1)-1 for m in range(4**V)] for x in range(V)])
def regroup(name,V,bonds,src,snk,N,m,d=2):
    q=charge(V); T={e:hopT(V,*e) for e in bonds}; Ps=pairP(V,*src); Pk=pairP(V,*snk).T; dg=d**np.abs(q).sum(0)
    conf={}; 
    for i in range(4**V): conf.setdefault(tuple(q[:,i]),[]).append(i)
    slots=['P']+['T']*m+['K']+['T']*(N-m); dur=[1]*m+[0]+[1]*(N-m-1)+[1]       # interval i follows slot i ; cyclic
    n=len(slots); dur=[1]*(n); dur[m]=0 if m<n else 1
    op={'P':Ps,'K':Pk}; block={}
    def blk(o,key,c2,c1):
        k=(key,c2,c1)
        if k not in block: block[k]=o[np.ix_(conf[c2],conf[c1])]
        return block[k]
    nxt=defaultdict(list)
    for c1 in conf:
        for c2 in conf:
            for e in bonds:
                if np.any(blk(T[e],e,c2,c1)): nxt['T',c1].append((c2,e))
            for k in 'PK':
                if np.any(blk(op[k],k,c2,c1)): nxt[k,c1].append((c2,k))
    brute=defaultdict(int); nh=0; bad=0
    def follow(hist,hops):                                                      # two open curves from the sources
        segs=set(); used=set(); ends=[]; turns=0
        for x0 in src:
            x=x0; k=0
            up = hist[0][x]==1; i=0 if up else n-1                              # + starts after slot 0, or - ended before slot 0
            while True:
                segs.add((x,i,hist[i][x])); k=(i+1)%n if hist[i][x]==1 else i   # slot reached
                ev=hops[k]; j=(k-1)%n if hist[i][x]==1 else k                   # interval on the same side
                other=k if hist[i][x]==1 else (k-1)%n
                if ev is None or (ev not in ('P','K') and x not in ev): i=other; continue
                if ev=='K':
                    if x in snk: ends.append(x); break
                    i=other; continue
                if ev=='P': i=other; continue
                used.add((k,ev)); y=ev[0] if ev[1]==x else ev[1]                 # joins the other site of the hop
                if hist[k][y]==1: i=k                                            # departs upwards
                elif hist[(k-1)%n][y]==-1: i=(k-1)%n                             # departs downwards
                else: return None
                turns+= (hist[i][y]!=(1 if other==k else -1)); x=y
        return (frozenset(segs),frozenset(used),turns) if sorted(ends)==sorted(snk) else None
    def dfs(i,hist,hops,M):
        nonlocal nh,bad
        if i==n:
            if hist[-1]!=c0: return
            w=int(np.trace(M)) if M.shape[0]==M.shape[1] else 0
            nh+=1; g=follow(hist,hops)
            if g is None: bad+=1; return
            brute[g]+=w; return
        c1=hist[-1] if i else c0; s=slots[i]
        ch=list(nxt[s,c1]) + ([(c1,None)] if s=='T' else [])
        for c2,e in ch:
            B=np.eye(len(conf[c1]),dtype=int) if e is None else blk(T[e] if s=='T' else op[s],e,c2,c1)
            dfs(i+1,hist+[c2],hops+[e],(B@M)*(d**sum(map(abs,c2)) if dur[i] else 1))
    for c0 in conf: dfs(0,[],[],np.eye(len(conf[c0]),dtype=int))
    tot=np.eye(4**V)
    for i,s in enumerate(slots):
        O=(np.eye(4**V)+sum(T.values())) if s=='T' else op[s]; tot=(dg[:,None]**dur[i])*(O@tot)
    diff=0
    for (segs,used,_),w in brute.items():                                        # direct: hops of the curves, everything else restricted to the free sites
        S=[{x:c for x,k,c in segs if k==i} for i in range(n)]; uu=dict(used); M=np.eye(4**V)
        pr=[np.all([q[x]==c for x,c in s.items()],axis=0) if s else np.ones(4**V,bool) for s in S]
        for i,s in enumerate(slots):
            O=op[s] if s!='T' else (T[uu[i]] if i in uu else np.eye(4**V)+sum((T[e] for e in bonds if e[0] not in S[i] and e[1] not in S[i]),np.zeros((4**V,)*2)))
            M=((dg**dur[i])*pr[i])[:,None]*(O@(pr[i-1][:,None]*M))
        diff=max(diff,abs(np.trace(M)-w))
    print('  %-16s N=%d: histories %d, without two open curves %d, curve pairs %d; sum over pairs %d = trace %d; max |restricted trace - brute force| = %g'%(name,N,nh,bad,len(brute),sum(brute.values()),round(np.trace(tot)),diff),flush=True); need(bad==0 and diff==0 and sum(brute.values())==round(np.trace(tot)),name)
    return V,bonds,T,q,op,slots,list(brute)
def hoelder(data,U,trials):
    V,bonds,T,q,op,slots,gam=data; n=len(slots); worst=0
    E=lambda S:(np.linalg.eigh(np.diag(U/2*(q**2).sum(0).astype(float))-sum((T[e] for e in bonds if e[0] not in S and e[1] not in S),np.zeros((4**V,)*2))))
    cache={}; beta=2.5
    e0,_=E(()); Z=np.exp(-beta*e0).sum()
    for _ in range(trials):
        segs,used,turns=rnd.choice(gam); c=np.array([rnd.random()**2 for _ in range(n)]); c*=beta/c.sum(); uu=dict(used); M=np.eye(4**V); ell=0; S=[{x:v for x,k,v in segs if k==i} for i in range(n)]
        pr=[np.all([q[x]==v for x,v in s.items()],axis=0) if s else np.ones(4**V,bool) for s in S]
        for i,s in enumerate(slots):
            key=tuple(sorted(S[i])); 
            if key not in cache: cache[key]=E(key)
            w,X=cache[key]; O=op[s] if s!='T' else (T[uu[i]] if i in uu else np.eye(4**V))
            M=pr[i][:,None]*((X*np.exp(-c[i]*w))@(X.T@(pr[i][:,None]*(O@(pr[i-1][:,None]*M))))); ell+=c[i]*len(S[i])
        worst=max(worst,abs(np.trace(M))/(2*Z*np.exp(-U/2*ell)*2**(turns/2)))
    print('  U=%g: %d random curve pairs with random times: max |trace| / (2 Z e^{-U l/2} sqrt2^turns) = %.4f (must be <= 1)'%(U,trials,worst),flush=True); need(worst<=1,'Hoelder')
def telegraph(U,w,eps=.004):
    n=int(6/eps); f=np.zeros((2,2*n+1)); f[:,n]=1/eps; R=np.zeros(2*n+1); a,b=w*eps,2**.5*w*eps; dec=np.exp(-U/2*eps)
    for k in range(int(9/eps)):
        g=np.array([np.roll(f[0],1),np.roll(f[1],-1)])*dec; g[0,0]=0; g[1,-1]=0; R+=eps*(f[0]+f[1])*(1 if k else .5); f=np.array([g[0]*np.exp(w*eps)*np.cosh(b)+g[1]*np.exp(w*eps)*np.sinh(b),g[1]*np.exp(w*eps)*np.cosh(b)+g[0]*np.exp(w*eps)*np.sinh(b)])
    D=((U/2-w)**2-2*w*w)**.5; C=(U/2+(2**.5-1)*w)/D
    v=[(R[n+2*int(s/eps/2)]+R[n+2*int(s/eps/2)+1])/2/(C*np.exp(-D*s)) for s in (.2,.5,1.,2.)]; print('  U=%g w=%g: path sum / formula C e^{-Delta s} at s=.2,.5,1,2: %s'%(U,w,' '.join('%.4f'%x for x in v))); need(max(abs(x-1) for x in v)<.02,'sum over one curve')
def ringE(V,N,U,phi):                                                             # ground energy of the ring with flux phi, Lanczos on integers
    import scipy.sparse as sp, scipy.sparse.linalg as sl
    nu=(N+1)//2; nd=N//2; st=lambda n:[sum(1<<i for i in c) for c in itertools.combinations(range(V),n)]; A,B=st(nu),st(nd); K=[]
    for S in (A,B):
        ix={s:i for i,s in enumerate(S)}; r=[];c=[];v=[]
        for s in S:
            for x in range(V):
                y=(x+1)%V
                if s>>y&1 and not s>>x&1:
                    z=s^(1<<y)^(1<<x); sg=-1 if (x>y and bin(s&((1<<(V-1))-2)).count('1')&1) else 1
                    r+=[ix[z],ix[s]]; c+=[ix[s],ix[z]]; v+=[-sg*np.exp(1j*phi/V),-sg*np.exp(-1j*phi/V)]
        K.append(sp.csr_matrix((v,(r,c)),shape=(len(S),)*2))
    q=np.array([[sum(((a>>x&1)+(b>>x&1)-1)**2 for x in range(V)) for b in B] for a in A]).ravel()*U/2
    H=sp.kron(K[0],sp.identity(len(B)))+sp.kron(sp.identity(len(A)),K[1])+sp.diags(q)
    return np.linalg.eigvalsh(H.toarray())[0] if len(q)<500 else sl.eigsh(H.tocsr(),k=1,which='SA',tol=1e-12)[0][0]
if __name__=="__main__":
    print('1. regrouping of all histories by the two open curves (integers, exact)')
    a=regroup('path of 3',3,[(0,1),(1,2)],(0,1),(1,2),5,3); b=regroup('triangle',3,[(0,1),(1,2),(0,2)],(0,1),(0,2),4,2); c=regroup('path of 4',4,[(0,1),(1,2),(2,3)],(0,1),(2,3),4,2)
    print('2. Hoelder step for single curve pairs')
    for U in (1.,6.,15.): hoelder(a,U,300); hoelder(b,U,300)
    hoelder(c,6.,80)
    print('3. sum over one curve (time steps .004, error of that order)'); telegraph(20.,3.); telegraph(12.,2.)
    print("4. stiffness V E''(flux 0) of rings, T = 0, U = 12: decreases with the length at density one, not when doped"); st={}
    for V,N in ((4,4),(6,6),(8,8),(6,4),(8,6)):
        h=.05; e=[ringE(V,N,12.,s*h) for s in (-1,0,1)]; st[V,N]=V*(e[0]-2*e[1]+e[2])/h**2; print('  V=%d N=%d: %.5f %s'%(V,N,st[V,N],'' if V==N else 'doped (control)'),flush=True)
    need(abs(st[8,8])<.2*abs(st[6,6])<.04*abs(st[4,4]) and min(st[6,4],st[8,6])>.5,'stiffness')
    print('memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print('RESULT ok' if not BAD else 'RESULT FAILED '+str(BAD))
