"""families.py WEIGHTS.. : the inequalities (a) to (f) of Lemma 7.4 with the allowance E, and (8.3), are stated for ALL lengths. Own cost tables. The tables have period 2 from length 6 on; the minimum over lengths <= 14 must equal the minimum over lengths <= 25. Integers 1/1000."""
import sys
same=pos=True
NE=(1,2,2,1)
for fn in sys.argv[1:]:
    w=[int(x) for x in [l for l in open(fn) if l[0]=='W'][-1][1:].replace('|',' ').split()]
    H=lambda K,t,n,k:w[24*K+12*t+3*min(n,3)+min(max(k,0),4)//2]; h=H(2,0,3,4); N=100
    def run(t,n,L):
        tot=L+1; d=0; c=0
        if n==0: K=(tot-1)%2; c=H(K,t,0,L-1); d=NE[K]
        elif tot%2:
            if n<2: return None
            c=H(3,t,n,L-1); d=1
        while d<tot: c+=H(2,t,n+d,L-1-d); d+=2
        return c
    def last(t,n,L):
        d=0; c=0
        if n==0: c=H(0,t,0,4); d=1
        while L-d>=2: c+=H(2,t,n+d,4); d+=2
        return c+(H(2,t,n+d,4)//2 if L-d else 0)
    R=[[None]+[run(t,0,L) for L in range(1,N)] for t in (0,1)]; I=[[None]+[last(t,0,L) for L in range(1,N)] for t in (0,1)]
    S=[None]+[max(run(t,n,L) for t in (0,1) for n in (2,3)) for L in range(1,N)]; SI=[None]+[max(last(t,n,L) for t in (0,1) for n in (2,3)) for L in range(1,N)]
    cr=[[None]+[f(t,n,L) for L in range(1,N)] for f in (run,last) for t in (0,1) for n in range(4)]
    per=max([0]+[L for X in R+I+[S,SI]+cr for L in range(1,N-2) if X[L] is not None and X[L+2] is not None and X[L+2]-X[L]!=h])      # last length without the period
    def fam(T):
        q={}; F=lambda L,l:[(I if l else R)[0][L],(SI if l else S)[L]]+([(I if l else R)[1][L]] if L>1 else []); mF=lambda L,l:min(F(L,l))
        e=max(0,max(R[0][L-i]+Y[1][M+i]-R[0][L]-Y[1][M] for Y in (R,I) for L in range(2,T) for i in range(1,L) for M in range(2,T))); q['-E']=-e; E=e
        q['a']=min(mF(L,l)+E-(I if l else R)[0][m] for l in (0,1) for L in range(2,T) for m in range(1,L)); q['a0']=min(X[1][L]-X[0][L] for X in (R,I) for L in range(2,T))
        q['b']=min(mF(L,0)+Y[1][M]+E-R[0][L-i]-Y[1][M+i] for Y in (R,I) for L in range(2,T) for i in range(1,L) for M in range(2,T)); q['b0']=min(mF(L,0)+Y[1][M]+E-Y[0][M+L] for Y in (R,I) for L in range(1,T) for M in range(2,T))
        one=min(mF(L,0) for L in range(1,T)); q['c']=min(one+R[1][M]+Y[1][Q]+E-R[0][m]-Y[1][Q+2] for Y in (R,I) for M in range(3,T) for m in (M,M-1,M-2) for Q in range(2,T)); q['c2']=min(one+R[1][2]+Y[1][Q]+E-Y[0][Q+2] for Y in (R,I) for Q in range(2,T))
        q['d']=min(one+R[1][M]+Y[1][Q]+E-Y[0][Q+1] for Y in (R,I) for M in range(2,T) for Q in range(2,T))
        q['e']=min([mF(L+j,l)+E-(SI if l else S)[L] for l in (0,1) for L in range(1,T) for j in range(1,T)]+[one+X[1][L]+E-Z[L] for X,Z in ((R,S),(I,SI)) for L in range(2,T)])
        q['f']=min([mF(L+j,l)+E-R[0][1]-X[1][L-1] for l,X in ((0,R),(1,I)) for L in range(3,T) for j in range(2,T)]+[one+X[1][L+j]+E-R[0][1]-X[1][L-1] for X in (R,I) for L in range(3,T) for j in range(0,T)])
        # Lemma 8.3, every position: l long, s* in 7..l, b in 1..4, next ray l1; own form without D
        cl=lambda l:min(run(t,n,l) for t in (0,1) for n in range(4) if run(t,n,l) is not None); ci=lambda l:min(last(t,n,l) for t in (0,1) for n in range(4))
        z=[]
        for l in range(7,T+7):
            for s in range(7,l+1):
                for b in range(1,5):
                    u=l-s
                    for X,lo in ((R,2),(I,7)):
                        for l1 in range(lo,T): z.append(cl(l)+X[1][l1]-E-((R[0][u]+X[1][l1+b]) if u else X[0][l1+b]))
                    if u+b>=7: z.append(ci(l)-E-I[0][u+b])
        q['8.3']=min(z); return q
    edge=min(R[t][L]*2-h*L for t in (0,1) for L in range(1+t,26)); pos&=edge>=0      # every ray costs at least eta per edge (Section 9 (f)); a ray behind a right corner has at least 2 edges
    A,B=fam(15),fam(26); same&=A==B and per<6; pos&=all(v>=0 for k,v in B.items() if k!='-E'); print(fn.split('/')[-1],'eta %d, last length without period %d'%(h//2,per),B)
print('RESULT families: lengths up to 14 and up to 25 give the same minimum: %s, all >= 0: %s'%(same,pos))
