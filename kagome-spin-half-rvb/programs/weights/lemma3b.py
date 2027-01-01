"""All inequalities between costs of rays that the proof of Lemma 3b (theorem version 3, section 6) uses, in integers (1/1000), from a weight file of the pair rule (last line that begins with W, 96 numbers).
R(t,L) = ray of L coarse edges after a corner of type t (0 left, 1 right), overshoot included; I(t,L) = last ray; C(L), CI(L) = run that goes straight on at a tip (largest over the possible histories). usage: lemma3b.py WEIGHTFILE..."""
import sys,functools
def table(fn):
    w=[int(float(x)) for x in [l for l in open(fn).read().split('\n') if l.startswith('W ')][-1][1:].replace('|',' ').split()]; assert len(w)==96
    H=lambda K,t,n,k:w[24*K+12*t+3*min(n,3)+min(k//2,2)]; NE=(1,2,2,1)
    @functools.lru_cache(None)
    def run(t,n,L):               # L edges and the overshoot
        c=0; left=L+1; K=(0 if left%2 else 1) if n==0 else (3 if left%2 else 2)
        while left>0: c+=H(K,t,n,max(left-2,1) if K==3 else left-2); left-=NE[K]; n+=NE[K]; K=2
        return c
    @functools.lru_cache(None)
    def last(t,n,L):
        c=0
        if n==0: c=H(0,t,0,99); n=1; L-=1
        while L>=2: c+=H(2,t,n,99); n+=2; L-=2
        return c+(H(2,t,n,99)//2 if L else 0)
    R=lambda t,L:run(t,0,L); I=lambda t,L:last(t,0,L); C=lambda L:max(run(t,n,L) for t in (0,1) for n in (2,3)); CI=lambda L:max(last(t,n,L) for t in (0,1) for n in (2,3)); tip=max(H(3,t,n,1) for t in (0,1) for n in (2,3)); return R,I,C,CI,tip
def check(fn):
    R,I,C,CI,tip=table(fn); B=range(1,21); M_=range(2,17); inf=10**15
    E=max(0,max(R(0,L-i)+R(1,M+i)-R(0,L)-R(1,M) for L in range(2,21) for i in range(1,L) for M in M_)); m=lambda L:min(R(0,L),C(L),R(1,L) if L>1 else inf); mi=lambda L:min(I(0,L),CI(L),I(1,L) if L>1 else inf); one=min(R(0,1),C(1))
    nxt=[(lambda M:R(1,M),lambda M:R(0,M)),(lambda M:I(1,M),lambda M:I(0,M))]     # next ray: with a corner behind it, or the last ray
    q={}
    q['(a) shorter first ray']=min(m(L)-R(0,L-y) for L in B for y in range(1,L)); q['(a) shorter last ray']=min(mi(L)-I(0,L-y) for L in B for y in range(1,L)); q['(a) left start not dearer than right start']=min(min(R(1,L)-R(0,L),I(1,L)-I(0,L))+E for L in range(2,21))
    q['(b) shift by i']=min(m(L)+N(M)+E-R(0,L-i)-N(M+i) for N,_ in nxt for L in B for i in range(1,L) for M in M_)
    q['(b) first ray vanishes']=min(m(L)+N(M)+E-N0(M+L) for N,N0 in nxt for L in B for M in M_)
    q['(c) a whole ray against two more edges on the next but one']=min(one+R(1,M)+N(P)+E-R(0,M-x)-N(P+2) for N,_ in nxt for M in range(2,17) for x in (0,1) for P in M_)
    q['(c) the same, shift by two, second ray vanishes']=min(min(one+R(1,2)+N(P)+E-N0(P+2),*[one+R(1,M)+N(P)+E-R(0,M-2)-N(P+2) for M in range(3,17)]) for N,N0 in nxt for P in M_)
    q['(d) two rays against one more edge (R15)']=min(one+R(1,M)+N(P)+E-N0(P+1) for N,N0 in nxt for M in M_ for P in M_)
    q['(e) straight on at a tip']=min([m(L+j)+E-C(L) for L in B for j in range(1,7)]+[mi(L+j)+E-CI(L) for L in B for j in range(1,7)]+[one+R(1,L)+E-C(L) for L in range(2,21)]+[one+I(1,L)+E-CI(L) for L in range(3,21)])
    q['(f) one more edge at a tip, then a right corner']=min([m(L+j)+E-tip-R(1,L) for L in range(2,21) for j in range(2,7)]+[mi(L+j)+E-tip-I(1,L) for L in range(3,21) for j in range(2,7)]+[one+R(1,L+1)+E-tip-R(1,L) for L in range(2,20)]+[one+I(1,L+1)+E-tip-I(1,L) for L in range(3,20)]+[one+E-tip])
    for k in list(q):
        if 'vanishes' in k or k[:3] in ('(c)','(d)'): q[k+' [E to spare]']=q[k]-E
    bad=[k for k,v in q.items() if v<0]; print(fn.split('/')[-1],'E',E); [print('   %-62s %8d'%(k,v)) for k,v in q.items()]; print('RESULT lemma3b',fn.split('/')[-1],'all >= 0:',not bad,bad)
for fn in sys.argv[1:]: check(fn)
