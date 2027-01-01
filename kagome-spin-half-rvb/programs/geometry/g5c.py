"""shields computed again; writes zones5.h"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from g5 import *
for t in range(3):
    c={}
    for x in patch((0,0),0,t):
        for e in steps(x): c[e]=c.get(e,0)+1
    I={e for e in c if c[e]==2}; r={}
    for o in ((0,0),(1,0)):
        for d in (0,1,2):
            line=[fstep(add(o,mul(D[d],m)),d,i) for m in range(-4,4) for i in range(3)]; r[o,d]=all(e in set(coarse(o,d))|set(coarse(add(o,D[d+3]),d)) for e in line if e in I)
    print('step',t,'line through node, direction, complete:',r)
Zt=lambda j:{(x,y) for x in range(-9,10) for y in range(-9,10) if not(x<=(-3,-2,-2)[j] or x+y<=(-3,-2,-2)[j] or y>=3 or y<=-3 or x+y>=(3,3,4)[j] or x>=(3,3,4)[j])}
def cl(o,d,t,M): C,_,_,_,E=cell(o,d,t,M); return C,E
FREED={}; ST={}; ZZ={}
for n in (0,1,2):
    S0=(-n,0); M=set(coarse(add(S0,D[4]),1))|set(coarse(S0,1))
    for m in range(n): M|=set(coarse((-m-1,0),0))
    for j in range(3):
        L,EL=cl((0,0),0,j,M|{fstep((0,0),0,i) for i in range(j)}); Z=Zt(j)
        def ok(X,d):
            if set(coarse(X,d))&M: return False
            for t in range(3):
                C,E=cl(X,d,t,M|{fstep(X,d,i) for i in range(t)})
                if C&L or E&EL: return False
            return True
        memo={}
        def okk(X,d):
            if (X,d) not in memo: memo[X,d]=ok(X,d)
            return memo[X,d]
        cand=[p for p in Z if p[0]<-n]; best=None
        # largest free set: all subsets of the candidates (at most 2^12)
        good={p:all(okk(p,d) and okk(add(p,D[d]),d+3) for d in range(6) if add(p,D[d]) not in Z and add(p,D[d])[0]<-n) for p in cand}; c=[p for p in cand if good[p]]
        pair={(p,q):all(okk(p,d) and okk(q,d+3) for d in range(6) if add(p,D[d])==q) for p in c for q in c}
        for r in range(len(c),-1,-1):
            for S in itertools.combinations(sorted(c),r):
                if all(pair[p,q] for p in S for q in S): best=S; break
            if best is not None: break
        st=[]
        for m in (-1,0,1):
            X=add(S0,mul(D[1],m))
            for d in (2,3):
                Y=add(X,D[d])
                if X in Z and okk(X,d) and (Y not in Z or Y in best): st.append((X,d))
        FREED[n,j]=set(best); ST[n,j]=st; ZZ[n,j]=Z-set(best); print('n',n,'j',j,'zone',len(Z),'freed',len(best),sorted(best),'starts at dead nodes of the older line',st)
        # control: do cut steps of the older line survive?
        lost=[(m,i) for m in (-1,0) for i,e in enumerate(coarse(add(S0,mul(D[1],m)),1)) if sum(e<=x for x in L)==2]; print('    steps of the older line inside the lost cell:',lost)
import os
OUTF=os.environ.get('ZOUT','zones5.h')
with open(OUTF,'w') as f:
    f.write('// made by g5c.py (third program)\n#include <vector>\nstruct P2{int x,y;}; struct S3{int x,y,d;};\nstatic const std::vector<P2> DEAD[4][3]={\n')
    for n in (0,1,2): f.write('{'+','.join('{'+','.join('{%d,%d}'%p for p in sorted(ZZ[n,j]))+'}' for j in range(3))+'},\n')
    f.write('{'+','.join('{'+','.join('{%d,%d}'%p for p in sorted(Zt(j)))+'}' for j in range(3))+'}};\nstatic const std::vector<S3> SHST[4][3]={\n')
    for n in (0,1,2): f.write('{'+','.join('{'+','.join('{%d,%d,%d}'%(p[0],p[1],d) for p,d in ST[n,j])+'}' for j in range(3))+'},\n')
    f.write('{{},{},{}}};\n')
if os.environ.get('ZREF'):
    a,b=[open(x).read().split('\n')[1:] for x in (OUTF,os.environ['ZREF'])]; print('RESULT zones5.h','equal' if a==b else 'DIFFERENT')
