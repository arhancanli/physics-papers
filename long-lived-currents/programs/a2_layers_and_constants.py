# Tests, group a, program 2 (floating point; below 100 MB, some seconds): 3 layers x 2 columns, charge configurations in dictionaries, |n| <= 2.
# Lemma 5.2, the upper bound for e(phi), Lemma 5.3, the printed constants, the derivatives of the cut-off function in Section 6.
# usage: python a2_layers_and_constants.py [control].  Control: the bar touches its islands with J/4 instead of J. Lemma 5.2 does not apply; the test must refuse.
import itertools, math, cmath, random, resource, sys
END=.25 if 'control' in sys.argv[1:] else 1.
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh
CUT=2
def ground(sites,bonds,ends,U,J,neutral):
    # bonds: (x,y,phase) term -J cos(th_y-th_x-phase); ends: (x,phase) term -J cos(th_x-phase)
    st=[s for s in itertools.product(range(-CUT,CUT+1),repeat=sites) if not neutral or sum(s)==0]; idx={s:i for i,s in enumerate(st)}
    r,c,v=[],[],[]
    def add(i,s,moves,amp):
        s=list(s)
        for x,dn in moves: s[x]+=dn
        j=idx.get(tuple(s))
        if j is not None: r.append(j);c.append(i);v.append(amp)
    for i,s in enumerate(st):
        r.append(i);c.append(i);v.append(U/2*sum(a*a for a in s))
        for x,y,p in bonds:
            add(i,s,((y,1),(x,-1)),-J/2*cmath.exp(-1j*p)); add(i,s,((y,-1),(x,1)),-J/2*cmath.exp(1j*p))
        for x,p in ends:
            add(i,s,((x,1),),-END*J/2*cmath.exp(-1j*p)); add(i,s,((x,-1),),-END*J/2*cmath.exp(1j*p))
    w,u=eigsh(coo_matrix((v,(r,c)),shape=(len(st),)*2).tocsc(),k=1,which='SA'); return w[0],u[:,0],st
def torus(phi,U,J):
    s=lambda j,y:2*(j%3)+y
    b=[(s(j,y),s(j+1,y),phi if j==2 else 0.) for j in range(3) for y in (0,1)]+[(s(j,0),s(j,1),0.) for j in range(3)]
    return ground(6,b,[],U,J,True)[0]
def bar(phi,U,J):   # layers 1,2 free; layer 0 frozen at phase 0 and phi
    s=lambda j,y:2*(j-1)+y
    b=[(s(1,y),s(2,y),0.) for y in (0,1)]+[(s(j,0),s(j,1),0.) for j in (1,2)]
    return ground(4,b,[(s(1,y),0.) for y in (0,1)]+[(s(2,y),phi) for y in (0,1)],U,J,False)
bad=0
for U,J in ((2.,1.),(4.,1.),(3.,2.)):
    t0=torus(0,U,J); e0,v,st=bar(0,U,J)
    d=[(float(bar(p,U,J)[0]-e0),float(torus(p,U,J)-t0),J*p*p/2*2/3) for p in (.7,1.6,2.6,math.pi)]
    f=[2/3,2/3,1/3,1/3]; Q=sum(abs(a)**2*sum(g*n for g,n in zip(f,s))**2 for a,s in zip(v,st))
    cf=2*(4/9+1/9+1/9); bd=.5*math.sqrt(J*cf*sum(g*g for g in f)/U)
    bad+=any(a<b-1e-9 or a>c+1e-9 for a,b,c in d)+(Q>bd)
    print("U,J",U,J,"bar/torus/upper",[tuple(round(z,4) for z in q) for q in d],"Q %.4f <= %.4f"%(Q,bd))
# constants
x2=1/3-2/math.pi**2; c1=2*math.sqrt(math.pi**2/8*x2/2); bad+=(c1>.5681)+(x2>.1307)
c2=6*math.sqrt(2)*math.e*math.pi**2/8*math.sqrt(2); bad+=(c2>41)
c3=2*math.sqrt(math.pi**2*x2/4); bad+=(c3>1.14)
c4=(8*math.sqrt(12)*2/math.sqrt(16)+16*math.sqrt(6))*math.e/4*math.pi**2/16*math.sqrt(2); bad+=(c4>32)
c5=math.pi/4*math.pi*(1-2**-.5)/math.sqrt(2); bad+=(c5<.511); c6=math.pi**2/2/math.sqrt(8); bad+=(c6<1.744)
c7=(2.5-math.pi/2**.5)/(math.pi-math.pi/2**.5); bad+=(c7<.3); c8=.5/math.sqrt(3); bad+=(c8>.289)
print("constants",[round(z,4) for z in (x2,c1,c2,c3,c4,c5,c6,c7,c8)])
# gradient and Laplacian of the cut-off, random points, finite differences (kappa=5, m=16)
random.seed(1); k=5.; m=16
P=lambda s:1. if s>=1 else (0. if s<=0 else (2*s*s if s<.5 else 1-2*(1-s)**2))
chi=lambda a:math.prod(P(k*(math.pi-abs(a[(i+1)%m]-a[i]))) for i in range(m)); gm=lm=0
for _ in range(3000):     # 1 to 15 bars in the cut-off zone with alternating signs, the others small; the closing bar must lie inside
    zone=set(random.sample(range(m-1),random.randint(1,m-1))); sg=1; a=[0.]; top=random.choice((.3,.7,1.))
    for i in range(m-1):
        if i in zone: a.append(a[-1]+sg*(math.pi-random.uniform(top-.3,top)/k)); sg=-sg
        else: a.append(a[-1]+random.uniform(-.05,.05))
    if abs(a[0]-a[-1])>=math.pi-1e-3: continue
    h=1e-4; c0=chi(a); g=l=0
    for i in range(m):
        q=a[:]; q[i]+=h; u=chi(q); q[i]-=2*h; w=chi(q); g+=((u-w)/2/h)**2; l+=(u+w-2*c0)/h/h
    gm=max(gm,math.sqrt(g)); lm=max(lm,abs(l))
bad+=(gm>4*math.sqrt(m)*k)+(lm>16*m*k*k)+(gm<2*k)+(lm<4*k*k); print("cut-off: |grad| max %.2f <= %.0f, |Laplace| max %.1f <= %.0f"%(gm,4*math.sqrt(m)*k,lm,16*m*k*k))
print("max rss MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print("RESULT","FAIL %d"%bad if bad else "all tests passed"); sys.exit(1 if bad else 0)
