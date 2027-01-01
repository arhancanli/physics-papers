# strip.py : exact double-layer transfer for the state sum_C z^|C| |C> (singlet coverings with holes) on an open strip, site by site. Used by bounds.py.
import numpy as np, scipy.sparse as sp, math
def tensors(P,B,cplx,first=False,last=False):
    # bonds as (x,y) with global positions x<y
    nb=[]
    for (i,j,d,zz) in B:
        x,y=i,j+d*P
        if x>y: x,y=y,x; 
        k=(x//P)*P; nb.append((x-k,y-k,zz))
    maxd=max(y for x,y,_ in nb)//P+1
    def front(t): # slots open after site t (global, in steady state)
        F=[(x+c*P,y+c*P,zz) for c in range(-maxd-1,2) for x,y,zz in nb if x+c*P<=t<y+c*P]
        return sorted(F,key=lambda b:(b[0],b[1]))
    return nb,front
def step(states,Fi,Fo,t):
    """states: list of label tuples on slots Fi; returns new list and entries per physical p: (out,in,amp,nz) nz = pairs opened"""
    new={};E={0:[],1:[],2:[]}
    pos={(a,b):k for k,(a,b,_) in enumerate(Fi)}
    for ii,s in enumerate(states):
        inc=[k for k,(a,b,_) in enumerate(Fi) if b==t and s[k]]
        if len(inc)>1: continue
        keep={(a,b):s[k] for k,(a,b,_) in enumerate(Fi) if b!=t}
        def out(extra): return tuple(extra.get((a,b),keep.get((a,b),0)) for (a,b,_) in Fo)
        def add(p,o,amp,nz):
            j=new.setdefault(o,len(new)); E[p].append((j,ii,amp,nz))
        if inc:
            k=inc[0]; cr=sum(1 for l,(a,b,_) in enumerate(Fi) if s[l] and l!=k and a>Fi[k][0])
            add(s[k],out({}),-1.0 if cr&1 else 1.0,0)
        else:
            add(0,out({}),1.0,0)
            for (a,b,zz) in Fo:
                if a==t:
                    for p in(1,2): add(p,out({(a,b):3-p}),(zz if p==1 else -zz)/math.sqrt(2),1)
    return list(new),E
def chain(P,B):
    nb,front=tensors(P,B,None)
    st=[tuple([0]*len(front(-1)))]
    per=None
    for rep in range(8):                       # close the set of reachable labels
        cur=st; seq=[]
        for t in range(P):
            n,E=step(cur,front(t-1),front(t),t); seq.append((cur,n,E)); cur=n
        m=sorted(set(st)|set(cur))
        if m==sorted(st) : break
        st=m
    st=sorted(st); cur=st; seq=[]
    for t in range(P):
        n,E=step(cur,front(t-1),front(t),t)
        if t==P-1:
            ix={s:k for k,s in enumerate(st)}; E={p:[(ix[n[j]],i,a,z) for j,i,a,z in E[p]] for p in E}; n=st
        seq.append((len(cur),len(n),E)); cur=n
    return st,seq
def mats(seq,z,cplx):
    R=[]
    for ni,no,E in seq:
        A=[]
        for p in range(3):
            e=E[p]; d=np.array([a*z**k for _,_,a,k in e],dtype=complex if cplx else float)
            A.append(sp.csr_matrix((d,([x[0] for x in e],[x[1] for x in e])),shape=(no,ni)))
        R.append(A)
    return R
def apply(R,M,string=False):
    for A in R:
        N=None
        for p,a in enumerate(A):
            X=a@M; X=(a.conj()@X.T).T
            if string and p: X=-X
            N=X if N is None else N+X
        M=N
    return M
