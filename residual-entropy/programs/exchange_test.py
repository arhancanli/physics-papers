#!/usr/bin/env python3
# TEST in floating point of two steps of Section 6: the exchange identity (one-dimensional cell, exact enumeration) and the
# telescoping inequality for concave functions.
# mu = stationary Markov chain, energy = random pair terms + random range-2 terms; P,P' independent given the shell.
import itertools, random, math
def run(seed,n=4,r=2):
    R=random.Random(seed); q=2
    T=[[R.uniform(.1,1) for _ in range(q)] for _ in range(q)]; T=[[t/sum(row) for t in row] for row in T]
    pi1=T[0][1]/(T[0][1]+T[1][0]); pi=[1-pi1,pi1]
    J1={(a,b):R.uniform(-1,1) for a in range(2) for b in range(2)}; J2={k:R.uniform(-1,1) for k in J1}
    L=n+2*r; box=range(r,r+n)
    def prob(s):
        p=pi[s[0]]
        for a,b in zip(s,s[1:]): p*=T[a][b]
        return p
    def E(s):  # all terms that touch the box (they stay inside the cell, range 2 = shell width)
        e=0
        for i in range(L-1):
            if i in box or i+1 in box: e+=J1[s[i],s[i+1]]
        for i in range(L-2):
            if i in box or i+2 in box: e+=J2[s[i],s[i+2]]
        return e
    core=(R.randrange(2),R.randrange(2)); x=3; al=R.randrange(2)
    def N(s): return sum(1 for y in range(L-x) if (y in box or y+1 in box or y+x in box) and (s[y],s[y+1])==core and s[y+x]==al)
    sh={}
    for s in itertools.product(range(2),repeat=L): sh.setdefault(s[:r]+s[r+n:],[]).append((s,prob(s)))
    e0=ep=em=0.;d=0.;D=0.
    for S,l in sh.items():
        z=sum(p for _,p in l)
        for s,p in l:
            e0+=p*E(s)
            for t,p2 in l:
                w=p*p2/z; hi,lo=(s,t) if N(s)>=N(t) else (t,s)
                ep+=w*E(hi); em+=w*E(lo); d+=w*(N(hi)-N(lo)); D+=w*abs(N(s)-N(t))
    return abs(ep+em-2*e0),abs(d-D),D
m=[run(s) for s in range(12)]
print('RESULT max |E+ + E- - 2E| = %.1e ; max |difference of counts - mean absolute difference| = %.1e ; smallest mean abs difference %.3f'%(max(a for a,_,_ in m),max(b for _,b,_ in m),min(c for *_,c in m)))
# telescoping lemma: g concave, 0<=g(t+tau)-g(t)<=c tau  =>  int_0^1 (2g(t)-g(t+tau)-g(t-tau)) dt <= c tau^2
R=random.Random(5); worst=-1
for _ in range(300):
    c=R.uniform(.1,2); lines=[(R.uniform(0,1)*c,R.uniform(-1,1)) for _ in range(R.randrange(1,9))]; tau=R.uniform(.01,.9)
    g=lambda t:min(a*t+b for a,b in lines); M=4000
    I=sum(2*g((i+.5)/M)-g((i+.5)/M+tau)-g((i+.5)/M-tau) for i in range(M))/M; worst=max(worst,I/(c*tau*tau))
print('RESULT telescoping ratio max (must be <= 1): %.4f'%worst)
assert max(a for a,_,_ in m)<1e-12 and max(b for _,b,_ in m)<1e-12 and worst<=1+1e-9
print('RESULT exchange test: passed')
