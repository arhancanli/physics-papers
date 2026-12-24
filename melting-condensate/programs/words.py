# Exact tests (integers and fractions) of Section 3.1 and of the column amplitudes of Section 6. The proofs in the paper do not use this program.
import itertools, sys, numpy as np
from fractions import Fraction as F
from collections import Counter
O=[3,4,3]                                                          # squares of the matrix elements of S+
def paths(w):                                                      # closed level sequences l_0,...,l_n=l_0
    for s in range(4):
        l=[s]
        for a in w:
            l.append(l[-1]+a)
            if not 0<=l[-1]<=3: break
        else:
            if l[-1]==s: yield tuple(l[:-1])
def weight(w,l):                                                   # product over up steps of the square = product over all steps
    r=1
    for a,x in zip(w,l):
        if a==1: r*=O[x]
    return r
def tau(w,t0): return sum(weight(w,l) for l in paths(w)) if w else t0
bad=0
# (1) Lemma 3.1 path by path: the weighted inverse ratios of each path add up to at least 19/32, no path is counted with total weight above 1
for n in range(1,7):
    worst={6:F(0),4:F(0)}; low=F(9); over=0
    for w in itertools.product((1,-1),repeat=2*n-1):
        if sum(w)!=-1: continue
        minus=[j for j in range(2*n-1) if w[j]==-1]
        for t0 in (6,4):
            t=tau((1,)+w,t0)
            if t: worst[t0]=max(worst[t0],F(t,sum(tau(w[:j]+w[j+1:],t0) for j in minus)))
        if n<3: continue
        j1,j3,j3b,j2=minus[0],minus[1],minus[-2],minus[-1]; cnt=Counter()
        for P in paths((1,)+w):
            def cut(j,forward):                                    # delete the inserted + and letter j
                l=[P[i+1]-1 for i in range(j)]+[P[i+1] for i in range(j+1,2*n-1)] if forward else [P[i+1] for i in range(j)]+[P[i+1]+1 for i in range(j+1,2*n-1)]
                v=w[:j]+w[j+1:]; assert all(0<=x<=3 for x in l) and all(l[i]+v[i]==l[(i+1)%len(l)] for i in range(len(l)))
                return tuple(l),F(weight(v,l),weight((1,)+w,P))
            a,b=cut(j1,True),cut(j2,False); s=a[1]+b[1]; cnt[(j1,a[0])]+=1; cnt[(j2,b[0])]+=1
            if a[1]==F(1,4): c=cut(j3,True); assert c[1]>=F(3,16); s+=c[1]/2; cnt[(j3,c[0])]+=F(1,2)
            elif b[1]==F(1,4): c=cut(j3b,False); assert c[1]>=F(3,16); s+=c[1]/2; cnt[(j3b,c[0])]+=F(1,2)
            low=min(low,s)
        over+=any(v>1 for v in cnt.values())
    bad+=worst[6]>F(17,10) or worst[4]>F(5,2) or over>0 or (n>=3 and low<F(19,32))
    print('minus letters',n,'largest tau(+w)/sum: SU(3)',worst[6],'U(3)',worst[4],'| smallest weighted sum',low if n>2 else '-','| counted twice',over,flush=True)
r=F(tau((1,-1,1,-1),6),2*tau((1,-1),6)); print('control: the word +-+- has the ratio',r,'so 17/10 cannot be lowered'); bad+=r!=F(17,10)
# (2) Lemma 3.2: every way of cutting runs of minus letters into bunches of 1, 2, 3
v={1:F(1),2:F(4,3),3:F(1)}
def comps(n):
    if n==0: yield ()
    for p in (1,2,3):
        if p<=n:
            for q in comps(n-p): yield (p,)+q
for n in range(1,7):
    best=F(0)
    for w in itertools.product((1,-1),repeat=2*n-1):
        if sum(w)!=-1: continue
        t=tau((1,)+w,4)
        if not t: continue
        i=0; den=F(0)
        while i<len(w):
            j=i
            while j<len(w) and w[j]==-1: j+=1
            if j>i: den+=tau(w[:i]+w[i+1:],4)*min(sum(v[p] for p in q) for q in comps(j-i))
            i=max(j,i+1)
        best=max(best,t/den)
    bad+=best>F(5,2); print('bunches, minus letters',n,'largest ratio',best,'(allowed 5/2)')
# (3) amplitudes of one column with all placements of baryon segments. Link states: levels 0..3, 4 baryon upward, 5 baryon downward
s3=3**.5; Sp=np.zeros((4,4)); Sp[1,0]=s3; Sp[2,1]=2; Sp[3,2]=s3
def site(s,o):                                                     # o=0..3 meson letters, 4 baryon in, 5 baryon out, 6 both
    A=np.zeros((6,6)); lo,up=(0,3) if s==1 else (3,0)
    if o<4: A[:4,:4]=np.linalg.matrix_power(Sp if s==1 else Sp.T,o)
    if o==0: A[4,4]=A[5,5]=1
    if o==4: A[4,lo]=1; A[up,5]=1
    if o==5: A[up,4]=1; A[5,lo]=1
    if o==6: A[up,lo]=1
    return A
S={(s,o):site(s,o) for s in (1,-1) for o in range(7)}
for N in (4,6):
    best=[0,0]; ways=0
    for w in itertools.product(range(7),repeat=N):
        if not any(w): continue
        A=np.eye(6)
        for i,o in enumerate(w): A=S[(1 if i%2==0 else -1,o)]@A
        nS=sum(o for o in w if o<4); b=any(o>3 for o in w); r=np.trace(A)/(2.5*2**nS); best[b]=max(best[b],r)
        if b and nS==0: ways=max(ways,np.trace(A))
    bad+=max(best)>1+1e-9 or ways>2; print('N_t',N,'column: largest amplitude/(5/2*2^n) without baryon letters %.4f, with %.4f (allowed 1); placements at most %d'%(best[0],best[1],ways),flush=True)
print('RESULT words','PASS' if not bad else 'FAIL'); sys.exit(int(bad>0))
