"""channel.py GAP WEIGHTS.. : the inequalities for a ray of F with an old ray of C close to its left side (Lemma "channel"), integers in units of 1/1000.
A new plan starts at a node of C on the first line over the ray that C meets low: either with a ray of u >= 1 edges parallel to the long ray and then the next ray of F prolonged backwards by j edges, or (u = 0) with this prolonged ray only.
Wanted: E + R0(u) + R1(l1+j) <= c(l) + R1(l1) (u >= 1),  E + R0(j+l1) <= c(l) + R1(l1) (u = 0), both also with a last ray in place of R1 (l1 >= 7),
and E + I0(u+j) <= c_last(l) if the long ray is the last one (u+j >= 7);  l = u+j+D, D >= GAP, l >= 7, j >= 1, l1 >= 2; c(l) = the cheapest cost that the long ray can have in a plan (as ray 0: all classes (t,n)).
All cost tables have the period 2 from the length PER on (tested to 60; the reason: units with n >= 3 and k >= 4 in the middle), so u, j, l1 <= PER+1 and D = GAP, GAP+1 are enough: raising one of them by 2 raises the right side by at least as much as the left side."""
import sys
g=int(sys.argv[1]); allok=True; PER=6; NE=(1,2,2,1)
for fn in sys.argv[2:]:
    w=[int(x) for x in [l for l in open(fn) if l[0]=='W'][-1][1:].replace('|',' ').split()]; assert len(w)==96
    H=lambda K,t,n,k: w[24*K+12*t+3*min(n,3)+min(k,4)//2]; h=H(2,0,3,9)
    def run(t,n,L):
        m=L+1; c=0; first=True
        while m>0:
            K=(0 if m%2 else 1) if n==0 else (3 if m%2 and first else 2); assert not(K==3 and n<2); c+=H(K,t,n,m-2); m-=NE[K]; n+=NE[K]; first=False
        return c
    def last(t,n,L):
        c=0
        if n==0: c=H(0,t,0,9); n=1; L-=1
        while L>=2: c+=H(2,t,n,9); n+=2; L-=2
        return c+(H(2,t,n,9)//2 if L else 0)
    T=60; R=[[0]+[run(t,0,L) for L in range(1,T)] for t in (0,1)]; I=[[0]+[last(t,0,L) for L in range(1,T)] for t in (0,1)]
    cl=[None]+[min([run(t,n,L) for t in (0,1) for n in range(4) if not(n==1 and (L+1)%2) ]) for L in range(1,T)]          # n = 1 occurs only with an even number of edges left
    ci=[None]+[min([last(t,n,L) for t in (0,1) for n in range(4)]) for L in range(1,T)]
    cls=[[None]+[run(t,n,L) if not(n==1 and (L+1)%2) else None for L in range(1,T)] for t in (0,1) for n in range(4)]+[[None]+[last(t,n,L) for L in range(1,T)] for t in (0,1) for n in range(4)]       # every class by itself
    per=all(X[L] is None or X[L+2]-X[L]==h for X in [R[0],R[1],I[0],I[1],cl,ci]+cls for L in range(PER,T-2))
    E=max(0,max(X[0][L-i]*0+R[0][L-i]+X[1][M+i]-R[0][L]-X[1][M] for X in (R,I) for L in range(2,24) for i in range(1,L) for M in range(2,24)))
    q=[]; P=PER+2
    for D in (g,g+1):
        for j in range(1,P):
            for u in range(0,P):
                l=u+j+D
                if l<7: continue
                for X,lo in ((R,2),(I,7)):
                    for l1 in range(lo,lo+P): q.append((cl[l]+X[1][l1]-E-(R[0][u]+X[1][l1+j] if u else X[0][j+l1]),'next ray',D,u,j,l1))
                if u+j>=7: q.append((ci[l]-E-I[0][u+j],'long ray last',D,u,j))
    m=min(q); ok=per and m[0]>=0; allok&=ok; print(fn.split('/')[-1],'gap',g,'period 2 from length %d: %s'%(PER,per),'E',E,'far edge',h//2,'| smallest margin %d = %.3f far edges at'%(m[0],2*m[0]/h),m[1:])
print('RESULT channel gap >= %d'%g,'all margins >= 0' if allok else 'FAILS')
