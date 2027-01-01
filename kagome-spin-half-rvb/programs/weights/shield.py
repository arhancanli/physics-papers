"""Exact (integers): which coarse edges stay allowed after a loss when the lost patch is only the CELL of w and a cut line of the chain lies between.
Lost step j of e=(O,O1), O=(0,0), direction 0; right corner at S0=(-n,0), older ray of direction 1 (nodes S0-u1, S0-2u1, .. cut, overshoot to S0+u1).
Allowed new edge: its cell shares no triangle with the lost cell and no edge that is not cut."""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from geo import *
def fine(o,d,a=0,b=3): return {frozenset((add(mul(o,3),mul(D[d%6],t)),add(mul(o,3),mul(D[d%6],t+1)))) for t in range(a,b)}
def cell(o,d,t,M):
    P=[add(rot(p,d),add(mul(o,3),mul(D[d%6],t))) for p in QS]; T=TR(P); E={}
    for x in T:
        for e in itertools.combinations(x,2): E.setdefault(frozenset(e),[]).append(x)
    w=frozenset((add(mul(o,3),mul(D[d%6],t)),add(mul(o,3),mul(D[d%6],t+1)))); C=set(E[w]); st=[E[w][0]]; C={E[w][0]}
    while st:
        x=st.pop()
        for e in itertools.combinations(x,2):
            e=frozenset(e)
            if e not in M and len(E[e])==2:
                for y in E[e]:
                    if y not in C: C.add(y); st.append(y)
    assert set(E[w])<=C or w in M; return C,{frozenset(e) for x in C for e in itertools.combinations(x,2)}-M
def study(n,m,kind):
    S0=(-n,0); M=set()
    if kind=='right':
        for t in range(m): M|=fine(add(S0,mul(D[1],-t-1)),1)
        M|=fine(S0,1)
    for t in range(n): M|=fine((-t-1,0),0)
    res=[]
    for j in range(3):
        L,EL=cell((0,0),0,j,M|fine((0,0),0,0,j)); ok=set()
        for x in range(-6,7):
            for y in range(-6,7):
                for d in range(6):
                    X=(x,y); Y=add(X,D[d]); good=True
                    if fine(X,d)&M or Y in ((0,0),) or any(fine(Y,e)&M for e in range(6)): continue
                    for t in range(3):
                        C,EC=cell(X,d,t,M|fine(X,d,0,t))
                        if C&L or EC&EL: good=False; break
                    if good: ok.add((X,d))
        res.append(ok)
    return res
def deadnodes(n,j,ok,M,Z):
    """smallest set (greedy) of nodes such that every forbidden edge that is still to be cut has an end in it; starts: allowed edges that leave the shield to the left"""
    S0=(-n,0); bad=set()
    for x in range(-6,7):
        for y in range(-6,7):
            for d in range(6):
                X=(x,y); Y=add(X,D[d])
                if (X,d) not in ok and not fine(X,d)&M: bad.add(frozenset((X,Y)))
    for X in list(Z):                                   # an edge is allowed only if allowed in both directions; edges from the shield to the left are judged as starts
        pass
    shield={add(S0,mul(D[1],t)) for t in (-1,0,1)}|{(-t,0) for t in range(n+1)}
    keep=set(Z)
    for x in sorted(Z,key=lambda p:(p[0],-p[1])):       # try to free nodes, from the left
        if x in shield or x[0]>=-n: continue            # only nodes to the left of the shield
        k=keep-{x}
        if all((e&k) or (e&shield and not e<=shield and all(p in shield or p[0]<-n or (p[0]==-n) for p in e)) for e in bad if x in e): keep=k
    st=[(X,d) for X in (S0,add(S0,D[4])) for d in (2,3) if (X,d) in ok]
    # exact test: every edge between free nodes is allowed (both directions), every start is allowed
    for e in bad:
        p,q=tuple(e)
        assert p in keep or q in keep or p in shield or q in shield,(n,j,e)
    return keep,st
if __name__=='__main__':
    Z=lambda p,j,r:not(p[0]<=(j-r)//3 or p[1]>=3 or p[0]+p[1]>=-((-j-8)//3) or p[0]>=-((-j-8)//3) or p[1]<=-3 or p[0]+p[1]<=(j-r)//3)
    print('// made by shield.py: dead nodes and allowed starts after a loss at the distance n behind a right corner (older ray known for ONE coarse edge only)'); out=[]
    for n in (0,1,2):
        S0=(-n,0); M=fine(add(S0,D[4]),1)|fine(S0,1)
        for t in range(n): M|=fine((-t-1,0),0)
        R=study(n,1,'right')
        for j in range(3):
            z={(x,y) for x in range(-8,9) for y in range(-8,9) if Z((x,y),j,7)}; k,st=deadnodes(n,j,R[j],M,z); out.append((n,j,sorted(k),st)); print('// n %d j %d: zone %d -> %d nodes, freed %s, starts %s'%(n,j,len(z),len(k),sorted(z-k),st))
    print('static const vector<pair<int,int>> SHD[3][3]={'+',\n'.join('{'+','.join('{'+','.join('{%d,%d}'%p for p in out[3*n+j][2])+'}' for j in range(3))+'}' for n in range(3))+'};')
    print('struct SS{int x,y,d;}; static const vector<SS> SHS[3][3]={'+',\n'.join('{'+','.join('{'+','.join('{%d,%d,%d}'%(p[0],p[1],d) for p,d in out[3*n+j][3])+'}' for j in range(3))+'}' for n in range(3))+'};')
