"""One hexagon with its six triangles, spin 1/2, written for the paper from Section 2 (no code of the other programs). Exact ranks of integer matrices modulo two primes
(a lower bound of the rank over the rational numbers, so 'full rank' is proved).
(a) hexagon open: the map label -> sum of the coverings on 12 sites has rank 365 on the 365 labels of the right parity;
(b) one step of the ring cut: 729 labels, all of both parities, full rank 729 (the two cut ends carry own labels with positive weights, which do not change a rank)."""
import itertools,numpy as np
t={(0,0,0):1}                                        # tensor of a triangle, legs anticlockwise; singlets without 1/sqrt2
for a,b in ((1,2),(2,1)):
    s=1 if a==1 else -1; t[a,b,0]=s; t[0,a,b]=s; t[b,0,a]=s
def rank(M,p):
    M=M.copy()%p; r=0
    for c in range(M.shape[1]):
        i=np.nonzero(M[r:,c])[0]
        if len(i)==0: continue
        i=i[0]+r; M[[r,i]]=M[[i,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,p)%p; o=np.nonzero(M[:,c])[0]; o=o[o!=r]; M[o]=(M[o]-M[o,c][:,None]*M[r][None])%p; r+=1
        if r==M.shape[0]: break
    return r
def run(cut):
    # triangle i has the legs (ring step to i-1, outer leg, ring step to i+1); ring step i joins triangle i (third leg) and i+1 (first leg)
    rows={}; cols={}; ent={}
    for c in itertools.product(list(t),repeat=6):
        v=1; key=[]; lab=[]; ok=True
        for i in range(6): v*=t[c[i]]
        for i in range(6):
            a,b=c[i][2],c[(i+1)%6][0]
            if i==0 and cut: key.append(('own',a,b)); continue
            if (a==0)==(b==0): ok=False; break        # the spin is used by exactly one of its two triangles
            key.append(a or b)
        if not ok: continue
        for i in range(6): lab.append(c[i][1])          # own label of the outer leg: s = in use here; 0 = used outside, then the neighbour's label is a free spin
        # neighbour's label: own s -> 'in' (0), spin s stays in the state; own 0 -> 'out' with spin 1 or 2, the spin is a copy of the label
        for free in itertools.product((1,2),repeat=lab.count(0)):
            f=iter(free); L=[]; S=[]
            for x in lab:
                if x: L.append(0); S.append(x)
                else: y=next(f); L.append(y); S.append(y)
            k=(rows.setdefault(tuple(key+S),len(rows)),cols.setdefault(tuple(L),len(cols))); ent[k]=ent.get(k,0)+v
    M=np.zeros((len(rows),len(cols)),np.int64)
    for (i,j),v in ent.items(): M[i,j]=v
    return M
good=True
for cut,want in ((False,365),(True,729)):
    M=run(cut); G=M.T@M; r=[rank(G,p) for p in (1000003,998244353)]; good&=M.shape[1]==want and r==[want]*2
    print('ring step cut' if cut else 'hexagon open','labels',M.shape[1],'rank of the integer Gram matrix modulo two primes',r)
print('RESULT hexagon','PASS' if good else 'FAIL')
