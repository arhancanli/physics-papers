# exact test of the linear law: weight N_xy of two empty sites against N_0, open patches; and N_S for every set S on the torus of 12 sites
# identity used: <D|D'>_g = g(D) g(D') (-1)^(n/2-c) 2^(c-n/2), c = number of loops of the union, n covered sites
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from lat import *; import time
from fractions import Fraction
def patch(a,b):
    L=small(a+4,b+4); q=[L.pid[(i+1,j+1)] for i in range(a) for j in range(b)]; T=sorted({t for p in q for t in L.star(p)})
    return L,T
def coverings(L,T,empty):
    own={}
    for t in T:
        for x in L.tri[t]: own.setdefault(x,[]).append(t)
    sites=[x for x in own if x not in empty]; inner=[x for x in sites if len(own[x])==2]; pos={x:i for i,x in enumerate(inner)}
    rows={}
    for t in T:
        m=0;r=0
        for x in L.tri[t]:
            if x in empty: continue
            if len(own[x])==1: r^=1
            else:
                m^=1<<pos[x]                      # bit 1: used in own[x][0]
                if own[x][1]==t: r^=1
        # parity of uses = sum (bit or 1-bit) even
        while m:
            p=m.bit_length()-1
            if p in rows: m^=rows[p][0]; r^=rows[p][1]
            else: rows[p]=(m,r); break
        else:
            if r: return None
    free=[i for i in range(len(inner)) if i not in rows]; sol=np.zeros((1<<len(free),len(inner)),np.int8)
    for k,f in enumerate(free): sol[:,f]=(np.arange(1<<len(free))>>k)&1
    for p in sorted(rows):
        m,r=rows[p]; v=np.full(len(sol),r,np.int8)
        for i in range(p):
            if m>>i&1: v^=sol[:,i]
        sol[:,p]=v
    idx={x:i for i,x in enumerate(sites)}; P=np.zeros((len(sol),len(sites)),np.int16); G=np.ones(len(sol),np.int64); U=np.ones(len(sol),np.int64)
    for t in T:
        tr=[x for x in L.tri[t]]; use=[]
        for x in tr:
            if x in empty: use.append(np.zeros(len(sol),bool))
            elif len(own[x])==1: use.append(np.ones(len(sol),bool))
            else: use.append(sol[:,pos[x]]==(1 if own[x][0]==t else 0))
        assert np.all(sum(u.astype(int) for u in use)%2==0)
        for i in range(3):
            j=(i+1)%3; w=use[i]&use[j]
            if w.any(): P[w,idx[tr[i]]]=idx[tr[j]]; P[w,idx[tr[j]]]=idx[tr[i]]; G[w]*=g[3*t+i]
    return P,G,len(sites)
def norm(P,G,n,flux=True):
    tot={}; N=len(P); off=np.arange(n,dtype=np.int16)
    for a in range(N):
        Q=P[a:]; s=Q[:,P[a]]                       # s = D' after D
        m=np.broadcast_to(off,s.shape).copy()
        for _ in range(6):                          # pointer doubling, cycles up to 64
            m=np.minimum(m,np.take_along_axis(m,s,1)); s=np.take_along_axis(s,s,1)
        c=(m==off).sum(1)//2; w=(2 if True else 1)*np.ones(len(Q),np.int64); w[0]=1
        w*=(G[a]*G[a:] if flux else 1)*(1-2*((n//2-c)&1))
        for k,v in zip(*[x for x in (np.unique(c),)]*2): tot[int(k)]=tot.get(int(k),0)+int(w[c==k].sum())
    peak(); return sum(Fraction(v,2**(n//2-k)) for k,v in tot.items())
t0=time.time()
for a,b in ((2,5),(3,4)):
    L,T=patch(a,b); g=L.flux(); cnt={}
    for t in T:
        for x in L.tri[t]: cnt[x]=cnt.get(x,0)+1
    drop=set()
    if len(cnt)%2: drop={min(x for x in cnt if cnt[x]==1)}
    P,G,n=coverings(L,T,drop); N0=norm(P,G,n); U0=norm(P,G,n,False)
    print('patch',a,'x',b,'hexagons, sites',n,'coverings',len(P),'N_0',N0,'=%.4f'%N0,'[%.0fs]'%(time.time()-t0),flush=True)
    pos=lambda x:np.array(L.pts[x//3])+np.array(U[x%3])/2
    line=[3*L.pid[((1 if a==2 else 2),j+1)]+1 for j in range(0,b-1)]+[3*L.pid[((1 if a==2 else 2),1)]+0]
    x=line[0]
    for y in line[1:]:
        P,G,n2=coverings(L,T,drop|{x,y}); r=norm(P,G,n2)/N0; u=norm(P,G,n2,False)/U0
        assert .2<r<.35
        d=pos(y)-pos(x); dist=max(abs(d[0]),abs(d[1]),abs(d[0]+d[1]))
        print('   empty sites at distance %.1f: N_xy/N_0 = %.6f   control without flux %.6f  coverings %d [%.0fs]'%(dist,r,u,len(P),time.time()-t0),flush=True)
L=small(2,2); n=L.n; g=L.flux(); b=[(L.bonds[j][2],L.bonds[j][3],g[j]) for j in range(len(g))]; c,v=np.zeros(1,np.int64),np.ones(1); res=[]
for k in range(0,7):
    if k: c,v=addpairs(c,v,b,n); v=v/k
    occ=(c&4095)|(c>>12); u,i=np.unique(occ,return_inverse=True); w=np.bincount(i,v*v); res.append((12-2*k,len(u),w.min(),w.max()))
N0=res[-1][3]
for s,m,lo,hi in res[:-1]: print('12 sites, |S| =',s,'sets',m,'(N_S/N_0)^(1/|S|) between %.4f and %.4f'%((lo/N0)**(1/s),(hi/N0)**(1/s)))
assert all(hi/N0<1 for s,m,lo,hi in res[:-1]); print('holes.py passed')
print('peak MB %.0f'%peak())
