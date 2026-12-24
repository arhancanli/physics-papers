# Tries to refute the finite statements of the paper on small examples. Python 3.9 or newer, no packages. No part of a proof.
import itertools, math, random
from fractions import Fraction as Fr
random.seed(20261224); ok = True
def report(name, good, text=''):
    global ok; ok &= good; print(('ok   ' if good else 'FAIL ')+name+('  '+text if text else ''))

# 1. exact contact count (2.1): for N = 3 all walks y, for several walks x: integral of w(x,y) = rho z N
D = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
add = lambda a,b: (a[0]+b[0],a[1]+b[1],a[2]+b[2])
def w(x,y): return sum(1 for a in x for b in y if (a[0]-b[0],a[1]-b[1],a[2]-b[2]) in D)
N = 3; good = True; self_seen = 0
shapes = [((0,0,0),u,add(u,v)) for u in D for v in D]
for x in random.sample(shapes,6):
    tot = Fr(0)
    for s in shapes:
        for a in itertools.product(range(-6,7),repeat=3): tot += Fr(w(x,[add(a,p) for p in s]),36)
    good &= tot/N == 6*N        # rho = 1: nu = (1/N) sum_a P_a
report('identity (2.1), all walks of 3 sites', good)

# 2. ferromagnets with 5 free spins and one fixed spin: path bound, adaptive random couplings, recursion inequality
n = 5; E = list(itertools.combinations(range(n+1),2)); conf = [(1,)+c for c in itertools.product((1,-1),repeat=n)]; idx = {e:k for k,e in enumerate(E)}
def mag(t,x,fix=()):
    num = den = 0.
    for s in conf:
        if any(s[f]<0 for f in fix): continue
        p = 1.
        for k,(i,j) in enumerate(E): p *= 1+t[k]*s[i]*s[j]
        num += p*s[x]; den += p
    return num/den
def paths(t,v=1,seen=frozenset({1})):
    T = lambda a,b: t[idx[(min(a,b),max(a,b))]]
    return T(v,0)+sum(T(v,u)*paths(t,u,seen|{u}) for u in range(1,n+1) if u not in seen)
bad = [0]*5; slack = 9.
for rep in range(150):
    c = random.choice([.1,.4,1.,2.]); K = [random.random()*c*(random.random()<.7) for _ in E]; t = [math.tanh(k) for k in K]; m = mag(t,1)
    bad[0] += m > paths(t)+1e-12
    e = random.randrange(len(E)); hi = t[e]+(1-t[e])*random.random(); val = 0.
    for v1,p1 in ((hi,t[e]/hi if hi>0 else 0.),(0.,1-(t[e]/hi if hi>0 else 0.))):
        t1 = list(t); t1[e] = v1; f = (e+(1 if v1>0 else 2))%len(E); h2 = t[f]+(1-t[f])*random.random()
        for v2,p2 in ((h2,t[f]/h2 if h2>0 else 0.),(0.,1-(t[f]/h2 if h2>0 else 0.))):
            if p1*p2>0: t2 = list(t1); t2[f] = v2; val += p1*p2*mag(t2,1)
    bad[1] += val > m+1e-12
    s = 0.
    for k,(i,j) in enumerate(E):
        if 1 in (i,j): y = i if j==1 else j; s += K[k]*(1. if y==0 else mag(t,y,(1,)))
    bad[2] += m > math.tanh(s)+1e-12; slack = min(slack,math.tanh(s)-m)
    ww = random.randint(1,40); q = random.random(); ss = random.uniform(q,1)
    bad[3] += ss*(1-(1-q/ss)**ww) > 1-(1-q)**ww+1e-12
    bad[4] += 1-(1-q)**ww > math.tanh(-ww*math.log(1-q))+1e-12
report('path bound (4.1), Lemma 5.1, inequality (9.1), stage 1 values of Section 10, tanh K >= 1-exp(-K)', bad==[0]*5, 'violations '+str(bad))

# 3. return probabilities of the walk and the constant of Lemma 5.3
def p2k(k):
    f = math.factorial; return sum(f(2*k)//(f(i)*f(j)*f(k-i-j))**2 for i in range(k+1) for j in range(k-i+1))/6**(2*k)
ex = [p2k(k) for k in range(0,41)]
pbar = lambda m: ex[(m+1)//2] if (m+1)//2 <= 40 else 2*(3/(2*math.pi*m))**1.5
report('sup_b P(S_m = b) <= (m+1)^(-3/2), m <= 80 (exact)', all(pbar(m) <= (m+1)**-1.5+1e-15 for m in range(81)))
CW = [24*sum((m+1)*pbar(m) for m in range(2*N+1))/math.sqrt(N) for N in (16,64,256,1024,4096,16384)]
report('constant of Lemma 5.3', max(CW) < 48, '24 sum (m+1) pbar_m / sqrt N = '+', '.join('%.1f'%c for c in CW))

# 4. mean-field equations of Part II
def a0(G):
    x = 1.
    for _ in range(200): x -= (x*math.exp(x)-G)/((1+x)*math.exp(x))
    return x
good = abs(a0(math.e)-1) < 1e-12; txt = []
for G in (0.5,1.5,2.5,2.7):
    u,l = G,0.
    for _ in range(60000): u,l = G*math.exp(-l),G*math.exp(-u)
    good &= abs(u-a0(G)) < 1e-6 and abs(l-a0(G)) < 1e-6 and a0(G) < 1
for m in (0.1,0.3,1.,2.5):
    G = math.exp(m/math.tanh(m)+math.log(m/math.sinh(m))); t = m/math.tanh(m); al,be = t+m,t-m
    u,l = G,0.
    for _ in range(60000): u,l = G*math.exp(-l),G*math.exp(-u)
    phi = al/(al+be)
    good &= G > math.e and a0(G) > 1 and abs(al-G*math.exp(-be)) < 1e-9 and abs(u-al) < 1e-6 and abs(l-be) < 1e-6 and abs(math.log(phi/(1-phi))-(al+be)*(2*phi-1)) < 1e-9
    c0 = 2*a0(G); good &= abs(c0-2*G*math.exp(-c0/2)) < 1e-9
report('mean-field equations: unique below e, three solutions above, outer iteration, coexistence curve, fixed point c_0', good)

# 5. symbol inequalities used in Lemma 15.1
good = True
for i in range(-1000,1000):
    r = i/1000
    for t in (1,2,5,20): good &= (r-r**(2*t))**2 <= 4*t*(1-r)+1e-12
    for N in (1,2,3,7,8,40): good &= N+2*sum((N-d)*r**d for d in range(1,N)) <= 2*N/(1-r)+1e-9
report('(p-p^2t)^2 <= 4t(1-p) and sum p^|i-k| <= 2N/(1-p) on a grid', good)

# 6. links (Theorem 2.5 (a)): exact enumeration on 5 possible coils, each present independently
def reach(adj,x,k,seen):
    return k == 0 or any(y not in seen and reach(adj,y,k-1,seen|{y}) for y in adj[x])
bad = 0
for rep in range(6):
    n = 5; pr = [1.]+[random.uniform(.3,1) for _ in range(n-1)]; phi = {e:random.uniform(0,.9) for e in itertools.combinations(range(n),2)}
    # U_k(x; allowed set S) = P(x starts an open path of k steps in the present coils of S), x itself present
    def U(x,k,S):
        vs = [y for y in S if y != x]; tot = 0.; es = [e for e in phi if e[0] in S+[x] and e[1] in S+[x]]
        for pres in itertools.product((0,1),repeat=len(vs)):
            on = {x}|{y for y,b in zip(vs,pres) if b}; pp = math.prod(pr[y] if b else 1-pr[y] for y,b in zip(vs,pres)); ee = [e for e in es if e[0] in on and e[1] in on]
            if pp == 0: continue
            for op in itertools.product((0,1),repeat=len(ee)):
                q = math.prod(phi[e] if b else 1-phi[e] for e,b in zip(ee,op)); adj = {y:[] for y in on}
                for e,b in zip(ee,op):
                    if b: adj[e[0]].append(e[1]); adj[e[1]].append(e[0])
                if reach(adj,x,k,{x}): tot += pp*q
        return tot
    for k in (1,2,3):
        rest = [1,2,3,4]; lhs = 1-U(0,k,rest); rhs = 1.
        for y in rest: rhs *= 1-pr[y]*phi[(0,y)]*(1. if k == 1 else U(y,k-1,[a for a in rest if a != y]))
        bad += lhs < rhs-1e-12
report('second proof of Theorem 2.5 (a): product form of (11.1) by exact enumeration', bad == 0, 'violations %d of 18'%bad)
print('RESULT check_lemmas '+('ALL OK' if ok else 'FAILED'))
