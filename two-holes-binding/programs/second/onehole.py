# SECOND PROGRAM, one hole. Lower bound for one hole in the t-J_z model over all spin states (t = 1, density term g = 1).
# Written separately from first/onehole.cpp; no common code. Same inequality (Section 3 of the paper): a positive function phi on all
# configurations with  sum_{c'} phi(c') <= (V(c)-E) phi(c)  for every c gives H >= E.  phi = u on a finite set I, phi = G(b) elsewhere.
# Flip sets are Python integers. The near sets are enumerated site by site, starting from the 12 sites around the hole.
# All decisions are made in integers.   usage: onehole.py J*1000:E*10000 ...
import sys
from itertools import product
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
S=48; H=24*S+24; OFF=(1,S,-1,-S); ONE=1<<H
MASKA=~((1<<H)|(1<<(H-1))); MASKB=~((1<<H)|(1<<(H-S)))
def brk(F): return ((F^(F>>1))&MASKA).bit_count()+((F^(F>>S))&MASKB).bit_count()
def hop(F,o):
    y=1<<(H+o); d=F&y
    F=(F^y) if d else (F|ONE)
    return F>>o if o>0 else F<<-o
XY=((1,0),(0,1),(-1,0),(0,-1))
Y12=list(XY)+sorted({(a+c,b+d) for a,b in XY for c,d in XY}-{(0,0)}); assert len(Y12)==12
def D(d):  # changes of b under the four hops, from the values at the 12 sites (dict)
    r=[]
    for k,(a,b) in enumerate(XY):
        v=d[(a,b)]
        new=sum(d[XY[j]]!=1-v for j in range(4) if j!=k)
        old=sum(d[(a+c,b+e)]!=v for c,e in XY if (a+c,b+e)!=(0,0))
        r.append(new-old)
    return tuple(sorted(r))
def bloc(d): return sum(d[(a+c,b+e)]!=d[(a,b)] for a,b in XY for c,e in XY if (a+c,b+e)!=(0,0))
# enumeration of all finite F (hole not in F) whose components all meet the 12 sites, b<=10. Sites are decided one by one, only
# neighbours of flipped sites are ever asked. |F|<=12 by Lemma 4 of the paper.
near={}; nodes=0; mxf=0
def rec(q,i,dec,b,nf):
    global nodes,mxf
    nodes+=1
    if i==len(q):
        F=0
        for (x,y),v in dec.items():
            if v: F|=1<<(H+x+S*y)
        near[F]=b; mxf=max(mxf,nf); return
    s=q[i]; nb=[(s[0]+c,s[1]+e) for c,e in XY]; nb=[z for z in nb if z!=(0,0)]
    for v in (0,1):
        bb=b+sum(1 for z in nb if z in dec and dec[z]!=v)
        if bb>10 or nf+v>12: continue
        dec[s]=v; add=[z for z in nb if z not in dec and z not in q] if v else []
        rec(q+add,i+1,dec,bb,nf+v); del dec[s]
sys.setrecursionlimit(10000)
rec(list(Y12),0,{},0,0)
assert all(brk(F)==b for F,b in near.items())
print('near sets with b<=10:',len(near),'  largest number of flipped sites:',mxf,flush=True)
def val(F): return {(x,y):(F>>(H+x+S*y))&1 for x,y in Y12}
nD={F:D(val(F)) for F in near}
idx={}; I=[]
def put(F):
    if F not in idx: idx[F]=len(I); I.append(F); return True
    return False
def ball(lev,d):
    for _ in range(d):
        nw=[]
        for F in lev:
            for o in OFF:
                K=hop(F,o)
                if put(K): nw.append(K)
        lev=nw
put(0); ball([0],9); s=[F for F,b in sorted(near.items(),key=lambda z:(z[1],z[0])) if b<=8 and put(F)]; ball(s,3)
allpat={}
for bits in product((0,1),repeat=12):
    d=dict(zip(Y12,bits)); k=D(d); allpat[k]=min(allpat.get(k,99),bloc(d))
BM=60
def rules():
    c=set()
    for F,b in near.items():
        if F not in idx: c.add((b,nD[F]))
        for e in range(b+4,11,2): c.add((e,nD[F]))
    for k,bl in allpat.items():
        for b in range(max(11,bl),BM+1): c.add((b,k))
    return c
def data():
    n=len(I); b=[brk(F) for F in I]; r=[];c=[];out=[[] for _ in I]; oid={}; O=[]
    for i,F in enumerate(I):
        for o in OFF:
            K=hop(F,o); j=idx.get(K)
            if j is not None: r.append(i); c.append(j)
            else:
                if K not in oid:
                    oid[K]=len(O); ins=[];ou=[]
                    for p in OFF:
                        Q=hop(K,p); q=idx.get(Q)
                        if q is None: ou.append(brk(Q))
                        else: ins.append(q)
                    O.append((K,brk(K),ins,ou))
                out[i].append(oid[K])
    return b,sp.csr_matrix((np.ones(len(r)),(r,c)),shape=(n,n)),out,O
def ext(): 
    m=0
    for F in I:
        while F: l=F&-F; p=l.bit_length()-1; m=max(m,abs(p//S-24),abs(p%S-24)); F^=l
    return m
C=rules(); bI,M,out,O=data(); assert abs(M-M.T).max()==0
for F in I[:4000]: assert tuple(sorted(brk(hop(F,o))-brk(F) for o in OFF))==D(val(F))
assert ext()<18; print('set I:',len(I),'  extent of I:',ext(),'  states next to I:',len(O),'  rules (pattern,b):',len(C),flush=True)
def findG(W):
    by={}
    for b,k in C: by.setdefault(b,[]).append(k)
    bs=sorted(by); arr={b:np.array(by[b])+b for b in bs}; G=np.ones(BM+8); lam=0
    for it in range(4000):
        N=np.zeros_like(G)
        for b in bs: N[b]=G[arr[b]].sum(1).max()/(W(b)/1e4)
        N[BM+1:]=N[BM]; lam=max(N[b]/G[b] for b in bs if G[b]>1e-25); N=.5*(N+G); N/=N.max(); N[N==0]=1e-30
        if it>200 and abs(N-G).max()<1e-13: break
        G=N
    return G,lam
def prove(j,e):
    W=lambda b:20*j+5*j*b-e
    SC=2.0**100
    G,lam=findG(W); g=[max(1,int(x*SC)) for x in G]; g=g[:BM+1]+[g[BM]]*20
    R1=all(sum(g[b+x] for x in k)*10**4<=W(b)*g[b] for b,k in C)
    R2=all(sum(g[b+x] for x in k)*10**4<=W(b)*g[b] for k in allpat for b in range(BM+1,BM+4)) and W(BM+4)>=40000
    n=len(I); w=np.array([W(b)/1e4 for b in bI]); src=np.array([sum(float(G[min(O[o][1],BM)]) for o in out[i]) for i in range(n)])
    A=sp.diags(w)-M; ev=sl.eigsh(A,k=1,which='SA',tol=1e-8)[0][0]+e/1e4      # upper bound for the lowest energy (floating point, for comparison only)
    x=np.zeros(n)
    for r in range(2):
        f=src+(1e-6*np.abs(x) if r else 0); x,_=sl.cg(A,f,x0=x,rtol=1e-12,maxiter=30000)
        for _ in range(20000):                                              # sweeps: small components get full relative accuracy
            y=(f+M@x)/w; d=np.abs(y-x).max() if x.min()<=0 else np.abs(y/x-1).max(); x=y
            if d<1e-10: break
    u=[int(z*SC) for z in x]; Mi=M.tolil().rows
    inside=min(u)>0 and all(W(bI[i])*u[i]>=10**4*(sum(u[q] for q in Mi[i])+sum(g[O[o][1]] for o in out[i])) for i in range(n))
    bad=sum(1 for K,b,ins,ou in O if W(b)*g[b]<10**4*(sum(u[q] for q in ins)+sum(g[z] for z in ou)))
    global LAST; LAST=(u,g)
    return ev,(R1 and R2 and inside and bad==0),'outside %d  large b %d  in I %d  next to I %d (%d bad)'%(R1,R2,inside,bad==0,bad)
if __name__=='__main__':
    allok=len(sys.argv)>1
    for a in sys.argv[1:]:
        j,e=map(int,a.split(':')); ev,ok,m=prove(j,e); allok&=ok
        print('J=%.3f E=%.4f  %s  => %s   (variational upper bound %.6f)'%(j/1e3,e/1e4,m,'PROVED' if ok else 'NOT PROVED',ev),flush=True)
    print('RESULT',allok); sys.exit(0 if allok else 2)
