"""Are the four classes right and complete? (1) every basis field of base.py is evaluated at random points from its formula and s1, s3 are applied: the signs must be those of its class.
(2) every pair of trigonometric types (or mean-flow component) occurs in exactly ONE class. (3) index lists and trigonometric types of programs 1 and 2 (imported only here, for comparison) against those of base.py."""
from base import *
from numpy.polynomial import legendre as Le
rng=np.random.default_rng(3);p=rng.uniform(-1,1,(3,40));p[0]*=3;p[2]*=1.7;bad=0;cnt=0;seen={}
def prof1(ty,j,y):
    P=Le.Legendre.basis(j)*math.sqrt(j+.5);a=P.integ(lbnd=-1);b=a.integ(lbnd=-1);return (a(y),P(y)) if ty else (b(y),a(y))
def vel(ty,l,n,j,t,ss,x,y,z):
    f=prof1(ty,j,y)
    if l+n==0: o=np.zeros_like(x);return np.array([f[0],o,o] if ss>0 else [o,o,f[0]])
    X,X1=(np.cos(al*l*x),-al*l*np.sin(al*l*x)) if t[0]==0 else (np.sin(al*l*x),al*l*np.cos(al*l*x));Z,Z1=(np.cos(ga*n*z),-ga*n*np.sin(ga*n*z)) if t[1]==0 else (np.sin(ga*n*z),ga*n*np.cos(ga*n*z));k2=(al*l)**2+(ga*n)**2
    return np.array([f[1]*X1*Z/k2,f[0]*X*Z,f[1]*X*Z1/k2]) if ty==0 else np.array([f[0]*X*Z1,0*x,-f[0]*X1*Z])/math.sqrt(k2)
Lz=2*math.pi/ga;R=np.array([1,1,-1])[:,None]
for c,(si,ss) in CLS.items():
    XZ=makeXZ(si,ss)
    for ty in (0,1):
        for l in range(5):
            for n in range(5):
                for j in range(2-ty,9):
                    t=XZ(ty,l,n,j)
                    if t is None: continue
                    x,y,z=p;v=vel(ty,l,n,j,t,ss,x,y,z);s1=R*vel(ty,l,n,j,t,ss,x+math.pi,y,Lz/2-z);s3=-vel(ty,l,n,j,t,ss,-x,-y,-z);bad+=abs(s1-ss*v).max()>1e-11 or abs(s3-si*v).max()>1e-11;cnt+=1;seen.setdefault((ty,l,n,j),[]).append(t if l+n else ('u' if ss>0 else 'w'))
want=lambda ty,l,n:sorted((a,b) for a in ((0,1) if l else (0,)) for b in ((0,1) if n else (0,))) if l+n else (['u','w'] if ty else [])
miss=sum(sorted(seen.get((ty,l,n,j),[]))!=want(ty,l,n) for ty in (0,1) for l in range(5) for n in range(5) for j in range(2-ty,9));print('fields tested',cnt,'wrong signs',bad,'; index sets not covered exactly once',miss)
sys.path.insert(0,DATA+'../programs');av=sys.argv;sys.argv=['x'];import p1a,p2a;d1=d2=dt=0;tot=0
for c,(si,ss) in CLS.items():
    XZ=makeXZ(si,ss);cl=p1a.NAMES[c];assert cl==(ss,si)
    for l in range(33):
        for n in range(29):
            for ty in (0,1):
                for q in (0,1):
                    me=[j for j in range(2-ty,60) if j%2==q and XZ(ty,l,n,j) is not None];pm=(q-2+ty)%2;a=[int(m)+2-ty for m in p1a.alist(ty,l,n,58+ty,pm,cl)];b=[int(j) for j in p2a.jl('PT'[ty],l,n,q,59,p2a.CLS[c])];tot+=1;d1+=me!=a;d2+=me!=b
                    if me and l+n: t=XZ(ty,l,n,me[0]);dt+=abs(p1a.coef(ty,l,n,pm,1,1,cl)-core.tc(t[0],l,1)*core.tc(t[1],n,1))>1e-15
print('index lists compared',tot,': different from program 1',d1,', from program 2',d2,', trigonometric types different from program 1',dt)
print('RESULT classes','OK' if not (bad or miss or d1 or d2 or dt) else 'FAIL')
