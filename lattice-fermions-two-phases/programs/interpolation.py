# Test of the interpolation formula (Lemma 6.1) in exact fractions, for N = 2, 3, 4 and all monomials F(s) = prod s_ij^{k_ij} with small exponents:
# F(1,...,1) = 1 must be the sum over all sequences of joining pairs of the integral over 1 >= t_1 >= ... >= t_k >= 0 of the derivative.
# There s_ij = t_r, r the step at which i and j come into the same block; s_ij = 0 if they stay apart. Standard library only.
from fractions import Fraction as Fr
from itertools import combinations, product
def sequences(N):
    pairs=list(combinations(range(N),2))
    def rec(blocks,seq,when):
        yield seq,when
        for l in pairs:
            a=[b for b in blocks if l[0] in b][0]; c=[b for b in blocks if l[1] in b][0]
            if a is not c:
                w=dict(when)
                for i in a:
                    for j in c: w[(min(i,j),max(i,j))]=len(seq)
                yield from rec([b for b in blocks if b is not a and b is not c]+[a|c],seq+[l],w)
    return rec([frozenset([i]) for i in range(N)],[],{})
def simplex(e):                    # integral of prod t_r^{e_r} over 1 >= t_1 >= ... >= t_k >= 0
    v=Fr(1); s=0
    for x in reversed(e): s+=x+1; v/=s
    return v
def total(N,k,rule):
    pairs=list(combinations(range(N),2)); tot=Fr(0)
    for seq,when in SEQ[N]:
        e=dict(zip(pairs,k)); c=1
        for l in seq: c*=e[l]; e[l]-=1
        if c==0: continue
        p=[0]*len(seq)
        for l in pairs:
            if e[l]==0: continue
            if l not in when: c=0; break
            p[when[l] if rule else 0]+=e[l]    # rule False: a wrong rule, all joined pairs get the largest parameter t_1
        if c: tot+=c*simplex(p)
    return tot
SEQ={N:list(sequences(N)) for N in (2,3,4)}; n=bad=wrong=0
for N,top in ((2,6),(3,3),(4,1)):
    for k in product(range(top+1),repeat=N*(N-1)//2):
        n+=1; bad+=total(N,k,True)!=1; wrong+=total(N,k,False)!=1
for k in ((2,1,1,0,1,2),(3,0,0,2,1,1),(2,2,2,2,2,2)): n+=1; bad+=total(4,k,True)!=1; wrong+=total(4,k,False)!=1
print('RESULT interpolation','PASS' if bad==0 else 'FAIL','monomials',n,'bad',bad); print('control: a wrong rule fails for',wrong,'of them:',wrong>0)
