# Test of the counting in Lemma 5.1 on the 4x4 torus (one space and one time direction): for every set A_0 of base sites the sum over all families W of
# disjoint winding loops with these base sites of y^(extra sites) e^(-a |space boundary of W|) is at most 1, if a = k(y e^{2a}),
# k(y) = y/(1-3y) + 3y^3/(1-3y)^2 (two dimensions: 3 continuations of a step instead of 7, and 2 boundary bonds per site instead of 6).
import math, collections
L=T=4; idx=lambda x,t:(t%T)*L+x%L
def nb(s): 
    x,t=s%L,s//L; return [(idx(x,t+1),1),(idx(x,t-1),-1),(idx(x+1,t),0),(idx(x-1,t),0)]
loops=[]
def dfs(st,s,path,hs,mask):
    for y,dh in nb(s):
        h=hs[-1]+dh
        if y==st and len(path)>=3:
            if h>0: loops.append((mask,path[:],hs[:],h//T))   # up-oriented winding loops only (reverse orientation = the other label)
        elif y>st and not mask>>y&1: dfs(st,y,path+[y],hs+[h],mask|1<<y)
for st in range(16): dfs(st,st,[st],[0],1<<st)
def base(path,hs,w): # base positions at slice 0: arrival sites of last up-crossings of levels -1/2 mod T
    n=len(path); t0=path[0]//L; H=[h+t0 for h in hs]; per=w*T; out=[]; 
    seq=[(path[i%n],H[i%n]+per*(i//n)) for i in range(-n*3,n*4)]  # lifted path
    ext=0; res=[]
    for lev in range(0,per,1): # last up crossing of level lev-1/2
        last=None
        for j in range(1,len(seq)):
            if seq[j-1][1]==lev-1 and seq[j][1]==lev: last=j
        res.append(seq[last][0])
    assert len(set(res))==len(res)
    return res,frozenset(r%L for r in res if r//L==0)
info=[]
for m,p,h,w in loops:
    r,b=base(p,h,w); assert len(b)==w; info.append((m,b,w,len(p)-w*T))
print('loops that wind upwards:',len(loops),', by winding:',collections.Counter(w for _,_,_,w in loops))
def bd(mask): return sum(1 for t in range(T) for x in range(L) if (mask>>idx(x,t)&1)!=(mask>>idx(x+1,t)&1))
bad=0
for z in (0.02,0.03,0.05):
    k=lambda u:u/(1-3*u)+3*u**3/(1-3*u)**2
    a=z
    for _ in range(500):
        n=k(z*math.exp(2*a)) if z*math.exp(2*a)<0.33 else 9; a=n
        if a>5: break
    assert a<5
    S=collections.defaultdict(float)
    def fam(i,mask,b,ex):
        S[b]+=z**ex*math.exp(-a*bd(mask))
        for j in range(i,len(info)):
            m,bb,w,e=info[j]
            if not m&mask: fam(j+1,mask|m,b|bb,ex+e)
    fam(0,0,frozenset(),0)
    m=max(v for b,v in S.items() if 0<len(b)<4); full=S[frozenset(range(4))]; bad+=m>1 or full>1+1e-12
    print('y=%.2f a=%.4f: largest sum over nonempty proper A_0: %.4f; A_0 = all sites: %.4f'%(z,a,m,full))
print('RESULT last passages '+('FAIL' if bad else 'PASS'))
