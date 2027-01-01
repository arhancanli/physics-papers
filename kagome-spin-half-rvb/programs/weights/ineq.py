"""inequalities 5.6 (a) to (e) and (f') of the replacements, written from the text (own cost tables), integers 1/1000. usage: ineq.py WEIGHTFILE"""
import sys
from functools import lru_cache
for fn in sys.argv[1:]:
    w=[int(x) for x in [l for l in open(fn) if l[0]=='W'][-1][1:].replace('|',' ').split()]
    H=lambda K,t,n,k:w[24*K+12*t+3*min(n,3)+min(k//2,2)]
    def run(t,n,L):                          # L edges, then the overshoot; units counted from the start
        m=L+1; c=0
        if n==0: K=0 if m%2 else 1
        else: K=3 if m%2 else 2
        while m: c+=H(K,t,n,m-2); e=(1,2,2,1)[K]; m-=e; n+=e; K=2
        return c
    def last(t,n,L):
        c=0
        if n==0: c=H(0,t,0,99); n=1; L-=1
        while L>1: c+=H(2,t,n,99); n+=2; L-=2
        return c+(H(2,t,n,99)//2 if L else 0)
    TM=26; big=10**12
    R=[[big]+[run(t,0,L) for L in range(1,99)] for t in (0,1)]; J=[[big]+[last(t,0,L) for L in range(1,99)] for t in (0,1)]
    C=[big]+[max(run(t,n,L) for t in (0,1) for n in (2,3)) for L in range(1,99)]; CJ=[big]+[max(last(t,n,L) for t in (0,1) for n in (2,3)) for L in range(1,99)]
    E=max(0,max(R[0][L-i]+R[1][M+i]-R[0][L]-R[1][M] for L in range(2,TM) for i in range(1,L) for M in range(2,TM)))
    # every kind of first ray of N with L edges: left start, from a tip, after a right corner (then one more ray precedes)
    first=lambda L,X:[X[0][L]]+[(C if X is R else CJ)[L]]+([X[1][L]] if L>1 else [])
    q={}
    q['a first ray shorter']=min(min(first(L,X))+E-X[0][m] for X in (R,J) for L in range(1,TM) for m in range(1,L))
    q['b shift by i, next ray right corner or last']=min(min(first(L,R))+Y[1][M]+E-R[0][L-i]-Y[1][M+i] for Y in (R,J) for L in range(2,TM) for i in range(1,L) for M in range(2,TM))
    q['b first ray vanishes']=min(min(first(L,R))+Y[1][M]+E-Y[0][M+L] for Y in (R,J) for L in range(1,TM) for M in range(2,TM))
    one=min(R[0][1],C[1])
    q['c one ray saved, ray after next two longer']=min(one+R[1][M]+Y[1][P]+E-R[0][m]-Y[1][P+2] for Y in (R,J) for M in range(3,TM) for m in (M-1,M-2) for P in range(2,TM))
    q['c M=2']=min(one+R[1][2]+Y[1][P]+E-Y[0][P+2] for Y in (R,J) for P in range(2,TM))
    q['d two rays saved, one edge more']=min(one+R[1][M]+Y[1][P]+E-Y[0][P+1] for Y in (R,J) for M in range(2,TM) for P in range(2,TM))
    q['e straight on at a tip']=min([min(first(L+j,X))+E-Z[L] for X,Z in ((R,C),(J,CJ)) for L in range(1,TM) for j in range(1,8)]+[one+X[1][L]+E-Z[L] for X,Z in ((R,C),(J,CJ)) for L in range(2,TM)])
    q["f' V1"]=min([min(first(L+j,X))+E-R[0][1]-X[1][L-1] for X in (R,J) for L in range(3,TM) for j in range(2,8)]+[one+X[1][L+j]+E-R[0][1]-X[1][L-1] for X in (R,J) for L in range(3,TM) for j in (0,1)])
    print(fn.split('/')[-1],'E',E,'far edge',H(2,0,3,99)/2,{k:v for k,v in q.items()},'ALL >= 0:',min(q.values())>=0)
