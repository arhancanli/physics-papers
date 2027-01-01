"""every single replacement of version 3, 5.3 (with V1) for a start with KNOWN arrival must not raise the cost (no allowance). Own list, derived from the contacts one by one; integers, 1/1000. A = cost of the first ray of N (R_0, R_1, C straight on at a tip), X = ray or last ray. Then the allowance of the starts that pay, by length. usage: ineqR.py WEIGHTS.."""
import sys
for fn in sys.argv[1:]:
    w=[int(x) for x in [l for l in open(fn) if l[0]=='W'][-1][1:].replace('|',' ').split()]; assert len(w)==96; H=lambda K,t,n,k:w[24*K+12*t+3*min(n,3)+min(k//2,2)]
    def run(t,n,L):
        m=L+1;c=0
        while m>0:
            K=(0 if m%2 else 1) if n==0 else (3 if (m%2 and c==0) else 2); c+=H(K,t,n,m-2); e=(1,2,2,1)[K]; m-=e; n+=e
        return c
    def last(t,n,L):
        c=0
        if n==0: c=H(0,t,0,99);n=1;L-=1
        while L>1: c+=H(2,t,n,99);n+=2;L-=2
        return c+(H(2,t,n,99)//2 if L else 0)
    N=75; R0,R1=[{L:run(t,0,L) for L in range(1,N)} for t in (0,1)]; J0,J1=[{L:last(t,0,L) for L in range(1,N)} for t in (0,1)]; C={L:max(run(t,n,L) for t in (0,1) for n in (2,3)) for L in range(1,N)}; CJ={L:max(last(t,n,L) for t in (0,1) for n in (2,3)) for L in range(1,N)}
    T=26; far=H(2,0,3,99)//2; q={}
    def put(k,v): q[k]=min(q.get(k,10**15),v)
    X=[(R0,R1,C),(J0,J1,CJ)]
    for A,AJ,lo in ((R0,J0,1),(R1,J1,2),(C,CJ,1)):
        for L in range(lo,T):
            for l in range(1,L): put('A  node of C, first ray shorter',A[L]-R0[l]); put('A  the same, last ray',AJ[L]-J0[l])
            for l in range(1,L-1): put('C0 straight on at a tip, two edges less',A[L]-C[l]); put('C0 last ray',AJ[L]-CJ[l])
            for a in range(3,L-1): put("C- (f') j >= 2",A[L]-R0[1]-R1[a-1]); put("C- (f') j >= 2, last ray",AJ[L]-R0[1]-J1[a-1])
            for Y0,Y1,Yc in X:
                for M in range(2,T):
                    if L>=2: put('C1,C2 shift, first ray gone, L >= 2',A[L]+Y1[M]-Y0[M+1])
                    if L>=3: put('C1,C2 shift, two edges against one',A[L]+Y1[M]-R0[L-2]-Y1[M+1])
                    put('first ray saved: node of C on the second ray',A[L]+Y1[M]-Y0[M]); put('first ray saved: straight on at a tip',A[L]+Y1[M]-Yc[M])
                    if M>=3: put("first ray saved: (f')",A[L]+Y1[M]-R0[1]-Y1[M-1])
                    for Z in range(2,T): 
                        put('first ray saved: shift on the second ray by one',A[L]+R1[M]+Y1[Z]-R0[M]-Y1[Z+1])
                        put('B  two rays saved, one edge more',A[L]+R1[M]+Y1[Z]-Y0[Z+1])
                        if M>=3: put('D  first ray saved, M-1, two edges more',A[L]+R1[M]+Y1[Z]-R0[M-1]-Y1[Z+2])
                        else: put('D  M = 2: two edges more',A[L]+R1[2]+Y1[Z]-Y0[Z+2])
    E={L:max([0]+[R0[L-i]+R1[M+i]-R0[L]-R1[M] for i in range(1,L) for M in range(2,T)]) for L in range(1,T)}
    fp1=min(A[L]-R0[1]-R1[L-2] for A in (R0,) for L in range(4,T)); c2=min(R0[L]+R1[M]-R0[L-1]-R1[M+1] for L in range(2,T) for M in range(2,T))
    print('RESULT ineqR',fn.split('/')[-1],'far edge',far,'| smallest of all:',min(q.values()),'ALL >= 0:',min(q.values())>=0)
    for k,v in sorted(q.items(),key=lambda x:x[1])[:6]: print('   %-55s %9d = %.3f far edges'%(k,v,v/far))
    print('   MISSING CASE x = -1, j = 1, 120 degrees: one edge against one: %d = %.3f far edges; the plan of V1 in its place: %d = %.3f'%(c2,c2/far,fp1,fp1/far),'| allowance by length 2..8 (far edges)',' '.join('%.3f'%(E[L]/far) for L in range(2,9)),'largest %.3f'%(max(E.values())/far))
