"""Exact test: V_T is injective for one hexagon T, spin 1/2. Direct from the definition (coverings and singlets), integers only, no tensors.
Six triangles 0..5 in a ring; inner sites a_i between i and i+1; outer site b_i at i. Each triangle receives 0 or 2 arrows; two arrows = singlet of these two spins, (01)-(10) anticlockwise.
Label: for every b_i: arrow in, or out with spin 0/1. Columns V|label> in (C^2)^12; Gram matrix by S_z sectors, LDL^T in fractions."""
import itertools
from fractions import Fraction as Fr
from collections import defaultdict
def coverings():
    for a in itertools.product((0,1),repeat=6):          # a_i = 1: arrow of the inner site i to triangle i+1, 0: to triangle i
        out=[]; ok=True
        for i in range(6):
            n=(a[i]==0)+(a[i-1]==1)                      # inner arrows into triangle i
            if n==0: b=None                              # then b_i must point out  (one arrow alone is not allowed)
            out.append(n)
        # n = 0: b out; n = 1: b in; n = 2: b out
        yield a,out
vec=defaultdict(lambda:defaultdict(int))                 # label -> {spin state: integer}, singlets without 1/sqrt2
norm={}
for a,n in coverings():
    pairs=[]; free=[]
    for i in range(6):
        prev,nxt,b=('a',(i-1)%6),('a',i),('b',i)
        # anticlockwise order of the sites at triangle i: prev, b(outer), nxt with one fixed sense for all i (ring run through anticlockwise: outer site lies between prev and next clockwise): cyc = (nxt, b, prev)
        cyc=[nxt,b,prev]; inn={nxt:a[i]==0,prev:a[i-1]==1,b:n[i]==1}
        act=[s for s in cyc if inn[s]]
        if len(act)==2:
            p,q=act; ip,iq=cyc.index(p),cyc.index(q)
            pairs.append((p,q) if (ip+1)%3==iq else (q,p))
        else: assert not act
        if n[i]!=1: free.append(i)
    for sp in itertools.product((0,1),repeat=len(pairs)):
        st={}; sg=1
        for (p,q),x in zip(pairs,sp): st[p]=x; st[q]=1-x; sg*=1 if x==0 else -1
        for fs in itertools.product((0,1),repeat=len(free)):
            s2=dict(st); lab=['i']*6
            for i,x in zip(free,fs): s2[('b',i)]=x; lab[i]=x
            key=tuple(s2[('a',i)] for i in range(6))+tuple(s2[('b',i)] for i in range(6)); vec[tuple(lab)][key]+=sg; norm[tuple(lab)]=len(pairs)
labs=sorted(vec,key=str); sec=defaultdict(list)
for l in labs: sec[sum(1 if x==1 else -1 for x in l if x!='i')].append(l)
def ldl(G):
    n=len(G); A=[[Fr(x) for x in r] for r in G]; piv=[]
    for k in range(n):
        p=A[k][k]
        if p<=0: return piv+[p]
        piv.append(p)
        for i in range(k+1,n):
            if A[i][k]:
                f=A[i][k]/p; Ai,Ak=A[i],A[k]
                for j in range(k,n):
                    if Ak[j]: Ai[j]-=f*Ak[j]
    return piv
print('labels',len(labs),'(all with an even number of spins: 1 + 60 + 240 + 64 =',1+15*4+15*16+64,')'); ok=True
def gram(L,c=Fr(0)):   # columns scaled so that a singlet has norm 1: factor 2^(-pairs/2); D G D with D = 2^(pairs) rational after conjugation: test G - c*2^pairs on integers
    return [[sum(v*vec[m].get(k,0) for k,v in vec[l].items())-(c*2**norm[l] if l==m else 0) for m in L] for l in L]
for c in (Fr(0),Fr(1,15),Fr(7,100)):
    res=[]
    for M in sorted(sec):
        if M<0: continue
        p=ldl(gram(sec[M],c)); res.append((M,len(sec[M]),len(p)==len(sec[M]) and p[-1]>0))
    print('rho_T >=',c,':',all(r[2] for r in res),res,flush=True)
print('RESULT hexagon: V_T injective',all(r>0 for M in sec if M>=0 for r in ldl(gram(sec[M]))),'; 1/15 must pass, 7/100 must fail')
