# Direct tests of the lemmas: odd islands cost D-U each (rings of pair islands), signed against ferromagnetic Ising models,
# partly filled cells cost 3U0/4-|mu|-2z|V| each (electrons), rhombus array numbers, density scan.  usage: lemmas.py SEED CASES
import sys, itertools, numpy as np
from scipy.special import ive
from scipy.optimize import brentq
from collections import defaultdict
import rings as R
rng=np.random.default_rng(int(sys.argv[1])); N=int(sys.argv[2]); cnt=defaultdict(lambda:[0,0,9e9])
def chk(k,big,small,tol=1e-9): c=cnt[k]; c[0]+=1; c[1]+=big<small-tol; c[2]=min(c[2],big-small)
def full(r,base,q,U,D,J,K,a,cut):               # all levels with the K links in `cut` removed, for each parity pattern of the cut islands
    KK=K.copy()
    for x in range(r.L):
        if x in cut or (x+1)%r.L in cut: KK[x]=0
    res=[]
    for S in range(r.L*(r.w-1)+1):
        idx,(M,)=r.sector(S,base,q,U,D,J,KK,[a]); M=M.toarray(); od=np.ones(len(idx),bool)
        for x in cut: od&=(r.dig[x,idx]+base[x])%2==1
        res.append((np.linalg.eigvalsh(M) if not cut else np.linalg.eigvalsh(M[np.ix_(od,od)]) if od.any() else np.zeros(0)))
    return np.concatenate(res)
for c in range(N):                              # odd islands
    L=3 if c%2 else 4; w=11 if L==3 else 7; r=R.Ring(L,w); U=rng.uniform(.5,2); D=U+rng.uniform(-.5,3); J=rng.uniform(0,2,L); K=rng.uniform(0,1.5,L); q=rng.uniform(-1,1,L); a=rng.uniform(0,2*np.pi); T=rng.uniform(.2,1); b=R.base_for(q,w)
    e0=full(r,b,q,U,D,J,K,a,()); Z=np.exp(-(e0-e0.min())/T).sum()
    for cut in ((0,),(0,1),(0,2)):
        e=full(r,b,q,U,D,J,K,a,cut); chk('odd islands: weight <= exp(-(D-U)|S|/T)',-(D-U)*len(cut)/T,np.log(np.exp(-(e-e0.min())/T).sum()/Z))
        chk('CONTROL same with D instead of D-U',-D*len(cut)/T,np.log(np.exp(-(e-e0.min())/T).sum()/Z))
for c in range(40*N):                           # signed Ising on random graphs of 7 sites
    n=7; P=[p for p in itertools.combinations(range(n),2) if rng.random()<.6]; s=np.array(list(itertools.product((1,-1),repeat=n))); t=rng.exponential(.5,len(P)); g=t*rng.uniform(-1,1,len(P)); e=np.where(rng.random(len(P))<.4,-1,1); B=np.array([s[:,x]*s[:,y] for x,y in P]).T
    z=lambda v:np.exp(B@v).sum(); chk('signed Ising: reversed/plain >= ferromagnet',z(e*g)/z(g),z(e*t)/z(t)); chk('CONTROL the other direction',z(e*t)/z(t),z(e*g)/z(g))
def electrons(L,U0,mu,V,K,t,quart,S,T):         # ring of L cells, 4 modes each; returns log weight of S partly filled and its bound
    M=4*L; n=2**M; c=np.arange(n); occ=((c[:,None]>>np.arange(M))&1).astype(np.int8); nc=np.stack([occ[:,4*x:4*x+4].sum(1) for x in range(L)],1).astype(float); tot=occ.sum(1)
    def ham(cut):
        H=[]; di=(U0*nc*(4-nc)/4-mu*(nc-2)).sum(1); [None for _ in ()]
        for x in range(L): di=di+V*(nc[:,x]-2)*(nc[:,(x+1)%L]-2)
        E=[]
        for Nn in range(M+1):
            idx=np.flatnonzero(tot==Nn); h=np.diag(di[idx])
            def hop(cr,an,amp):                  # product of creators cr (left to right) and annihilators an, with fermion signs
                v=idx.copy(); sg=np.ones(len(idx)); ok=np.ones(len(idx),bool)
                for m in an[::-1]: ok&=(v>>m)&1==1; sg*=1-2*(np.array([bin(k).count('1') for k in v&((1<<m)-1)])%2); v=v&~(1<<m)
                for m in cr[::-1]: ok&=(v>>m)&1==0; sg*=1-2*(np.array([bin(k).count('1') for k in v&((1<<m)-1)])%2); v=v|(1<<m)
                j=np.flatnonzero(ok); i=np.searchsorted(idx,v[j]); np.add.at(h,(i,j),amp*sg[j]); np.add.at(h,(j,i),amp*sg[j])
            for x in range(L):
                y=(x+1)%L
                if x in cut or y in cut: continue
                for m in range(4): hop([4*x+m],[4*y+m],-t)
                for m in (0,2): hop([4*x+m,4*x+m+1],[4*y+m+1,4*y+m],-K)
                hop([4*x+m for m in range(4)],[4*y+m for m in range(3,-1,-1)],-quart)
            if cut:
                od=np.ones(len(idx),bool)
                for x in cut: od&=(nc[idx,x]%4!=0)
                h=h[np.ix_(od,od)]
            if len(h): E.append(np.linalg.eigvalsh(h))
        return np.concatenate(E)
    e0=ham(()); e=ham(S); return np.log(np.exp(-(e-e0.min())/T).sum()/np.exp(-(e0-e0.min())/T).sum()), -((3*U0/4-abs(mu)-4*abs(V))/T-np.log(14))*len(S)
for c in range(max(2,N//4)):
    p=dict(U0=1.,mu=rng.uniform(-.3,.3),V=rng.uniform(-.05,.05),K=rng.uniform(-.5,.5),t=rng.uniform(-.5,.5),quart=rng.uniform(0,.3),T=rng.uniform(.05,.3))
    for S in((0,),(0,1)): l,b=electrons(3 if c%3==0 else 2,S=S,**p); chk('electrons: partly filled cells',b,l)
bad=0
for k,(n,b,m) in sorted(cnt.items()):
    con=k.startswith('CONTROL'); bad+=(b==0) if con else b; print(f'{k:48s} tests {n:5d} violated {b}  smallest margin {m:.2e}'+('  (must be violated)' if con else ''))
# every density: ground states of a ring of 4 with a uniform offset running from 0 to 2; the number is always even and takes the values 0, 2, 4, 6, 8
o=np.ones(4); seen=[]
for qq in np.linspace(0,2,41):
    q=np.full(4,qq); G=R.ground(R.Ring(4,9),R.base_for(q,9),q,1.,1.8,.8*o,.1*o,0.,4); seen.append(min(G,key=lambda n:G[n][1]))
print('numbers of pairs met when the offset runs from 0 to 2:',sorted(set(seen))); bad+=any(s%2 for s in seen)
# rhombus of four equal junctions, flux 1/2+d: link weight W(p); pair coherence excluded when (1/2) max log W(p)/W(p+pi) < (1/2)log(1+sqrt2)
p=np.linspace(0,2*np.pi,2001)
def lw(p,g,d):
    o=0
    for s in(1,-1): z=2*g*np.abs(np.cos((p+s*np.pi*(.5+d))/2)); o=o+np.log(ive(0,z))+z
    return o
for d in(.001,.003,.01,.02): print('rhombus flux 1/2+%.3f: pair coherence excluded in the square array above T = %.4f E_J'%(d,1/brentq(lambda g:.5*np.max(lw(p,g,d)-lw(p+np.pi,g,d))-.5*np.log(1+2**.5),1e-3,300)))
print('failures',bad,'peak MB %.0f'%R.mem()); sys.exit(int(bad>0))
