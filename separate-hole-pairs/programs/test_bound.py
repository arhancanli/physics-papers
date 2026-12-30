# Test (not part of the proof): B(c) from the third implementation on random clusters against the lower bounds beta_n of the logs
import sys, os, random, math
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from test_operator import cost, D0, nb
P=[tuple(map(float,l.split())) for l in open(sys.argv[1])][:2]; T=int(sys.argv[2]); beta={1:(.6572,.2169),2:(0,0),3:(.2244,1.0),4:(.9,1.2)}
rnd=random.Random(11); lo={}; bad=0
for t in range(T):
    n=rnd.randint(1,8); H=[(0,0)]; rad=rnd.randint(1,3)
    while len(H)<n:
        p=rnd.choice(H); a=rnd.randint(-rad,rad); b=rnd.randint(-rad,rad); q=(p[0]+a,p[1]+b)
        if abs(a)+abs(b)<=3 and q not in H: H.append(q)
    F=set()
    for _ in range(rnd.choice((0,0,1,1,2,2,3,4,6))):
        y=rnd.choice(nb(rnd.choice(H)))
        if rnd.random()<.3: y=rnd.choice(nb(y))
        if y not in H: F.add(y)
    for k,p in enumerate(P):
        J,V,lam,us,ut=p; a0,v0=D0(H,F,J,V)
        co=V*sum(1/math.hypot(p1[0]-q[0],p1[1]-q[1]) for i,p1 in enumerate(H) for q in H[:i])
        B=J/2*4*n+a0+co-n/2*(3.5*J+V-2*lam)-cost(tuple(H),frozenset(F),p); lo[(n,k)]=min(lo.get((n,k),1e9),B)
        if n in beta and B<beta[n][k]-1e-6: bad+=1; print("BELOW",n,H,F,B)
for n in range(1,9): print("n=%d smallest B in the sample: J=9 V=3.24 %.4f   J=9 V=4.14 %.4f"%(n,lo[(n,0)],lo[(n,1)]))
print("BOUND TEST","FAILED" if bad else "PASSED")
