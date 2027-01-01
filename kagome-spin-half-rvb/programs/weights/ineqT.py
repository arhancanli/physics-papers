"""ineqT.py WEIGHTS(96) : the inequalities (T1) to (T4) of claims/20261230-planB.md, section 2, WITHOUT the allowance E; integers (1/1000). R_t(L) = ray of L edges with overshoot after a left (t = 0) or right (t = 1) corner, J = last ray, C, CJ = straight on at a tip."""
import sys
for fn in sys.argv[1:]:
    w=[int(x) for x in [l for l in open(fn) if l[0]=='W'][-1][1:].replace('|',' ').split()]; assert len(w)==96 and all(x%2==0 for x in w)
    H=lambda K,t,n,k:w[24*K+12*t+3*min(n,3)+min(k//2,2)]
    def run(t,n,L):
        m=L+1; c=0; K=(0 if m%2 else 1) if n==0 else (3 if m%2 else 2)
        while m: c+=H(K,t,n,m-2); e=(1,2,2,1)[K]; m-=e; n+=e; K=2
        return c
    def last(t,n,L):
        c=0
        if n==0: c=H(0,t,0,99); n=1; L-=1
        while L>1: c+=H(2,t,n,99); n+=2; L-=2
        return c+(H(2,t,n,99)//2 if L else 0)
    T=28; X=range(1,T); big=10**15
    R=[{L:run(t,0,L) for L in range(1,70)} for t in (0,1)]; J=[{L:last(t,0,L) for L in range(1,70)} for t in (0,1)]; C={L:max(run(t,n,L) for t in (0,1) for n in (2,3)) for L in range(1,70)}; CJ={L:max(last(t,n,L) for t in (0,1) for n in (2,3)) for L in range(1,70)}
    E=max(0,max(R[0][L-i]+R[1][M+i]-R[0][L]-R[1][M] for L in range(2,T) for i in range(1,L) for M in range(2,T)))
    q={}
    A=[(R[0],J[0]),(R[1],J[1]),(C,CJ)]                                            # what the first ray of N can cost
    q['T1 shorter first ray']=min(min(a[L]-R[0][l],b[L]-J[0][l]) for a,b in A for L in range(2,T) for l in range(1,L))
    q['T2 shift by i, 2i edges']=min(a[L]+Y[1][M]-R[0][l]-Y[1][M+i] for a,_ in A for Y in (R,J) for L in range(3,T) for i in range(1,(L-1)//2+1) for l in range(1,L-2*i+1) for M in range(2,T))
    q['T2 first ray gone']=min(a[L]+Y[1][M]-Y[0][M+i] for a,_ in A for Y in (R,J) for L in range(2,T) for i in range(1,L//2+1) for M in range(2,T))
    q['T3 straight on at a tip']=min(min(a[L]-C[l],b[L]-CJ[l]) for a,b in A[:2] for L in range(3,T) for l in range(1,L-1))
    one=min(R[0][1],C[1])
    q['T4 (c) one ray saved']=min(one+R[1][M]+Y[1][P]-R[0][m]-Y[1][P+2] for Y in (R,J) for M in range(3,T) for m in (M-1,M-2) for P in range(2,T)); q['T4 (c) M = 2']=min(one+R[1][2]+Y[1][P]-Y[0][P+2] for Y in (R,J) for P in range(2,T))
    q['T4 (d) two rays saved']=min(one+R[1][M]+Y[1][P]-Y[0][P+1] for Y in (R,J) for M in range(2,T) for P in range(2,T))
    q["T4 (f')"]=min([min(R[0][L+j],R[1][L+j],C[L+j])-R[0][1]-R[1][L-1] for L in range(3,T) for j in range(2,9)]+[min(J[0][L+j],J[1][L+j],CJ[L+j])-R[0][1]-J[1][L-1] for L in range(3,T) for j in range(2,9)]+[one+Y[1][L+j]-R[0][1]-Y[1][L-1] for Y in (R,J) for L in range(3,T) for j in (0,1)])
    q['later ray: R_0(1) - E']=R[0][1]-E
    print('RESULT ineqT',fn.split('/')[-1],'E %d, far edge %d;'%(E,H(2,0,3,99)//2),', '.join('%s %d'%x for x in q.items()),'| ALL >= 0:',min(q.values())>=0)
