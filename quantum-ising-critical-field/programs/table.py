# Bounds by cluster size (Section 7). For every row both programs must accept the listed field and must not accept the field 0.001 closer to g_c.
# usage: table.py PROG1BINARY [scan]     (scan: find the fields with program 1 instead of checking the list)
import sys, re, subprocess
from fractions import Fraction as Q
If,I3=Q('1.0757'),Q('0.45536'); PY=[sys.executable,'-I','-B']; run=lambda c,i=None:subprocess.run(c,input=i,capture_output=True,text=True).stdout
def one(P,name,g): # rigorous numbers of program P at one field: flow, flow with cut, and the order inequality
    c=f'{name}:{g}:f'; L=run(PY+['bounds1.py'],run([sys.argv[1]],run(PY+['clusters.py',c]))) if P==1 else run(PY+['prog2.py',c])
    if 'E0' not in L: return None
    f=lambda k:[Q(v) for v in re.findall(k+r'<?>?= (\S+)',L)]; x=f('X')[0]; G=f('G') or [Q(0)]; d2=not name.startswith(('star','box','cube','ball')); l,I=(1+2*G[0]+(G[1] if len(G)>1 else 0),If) if d2 else (Q(1),I3)
    return {'flow':f('flow')[0]<1,'cut':f('flowcut')[0]<1,'order':l*l>Q(g)*x*I*I}
D=[('two','3.854','3.670'),('plus5','3.616','3.504'),('square9','3.445','3.367'),('square16','3.362','3.302'),('rect20','3.326','3.275'),('square21','3.316','3.270'),
   ('star7','5.642','5.525'),('box18','5.511','5.423'),('cube19','5.489','5.410'),('chain3','1.523','1.431'),('chain5','1.365','1.314'),('chain9','1.236','1.210'),('chain13','1.178','1.161')]
O=[('square9','2.609'),('square16','2.731'),('square21','2.765'),('star7','4.974'),('cube19','5.008')]
if len(sys.argv)>2:
    def first(name,key,a,b,up): # up: smallest field >= which key holds; else largest field at which it holds (steps of 0.001)
        while b-a>1:
            m=(a+b)//2; h=one(1,name,Q(m,1000))[key]
            if h==up: b=m
            else: a=m
        return (b if up else a)/1000
    for n,a,b in D: print(n,'flow',first(n,'flow',1000,6500,True),'cut',first(n,'cut',1000,6500,True),flush=True)
    for n,g in O: print(n,'order',first(n,'order',*((4500,5200) if g[0] in '45' else (2500,3000)),False),flush=True)
    sys.exit()
bad=0
for n,a,b in D:
    r=[one(P,n,a)['flow'] and one(P,n,b)['cut'] and not one(P,n,Q(a)-Q('0.001'))['flow'] and not one(P,n,Q(b)-Q('0.001'))['cut'] for P in (1,2)]; bad+=not all(r); print(f"{'ok  ' if all(r) else 'FAIL'} disorder {n}: flow < 1 from {a}, with cut from {b}",flush=True)
for n,g in O:
    r=[one(P,n,g)['order'] and not one(P,n,Q(g)+Q('0.001'))['order'] for P in (1,2)]; bad+=not all(r); print(f"{'ok  ' if all(r) else 'FAIL'} order {n}: up to {g}",flush=True)
print('TABLE:','ALL ROWS CONFIRMED BY BOTH PROGRAMS' if not bad else f'{bad} ROWS FAILED'); sys.exit(bad>0)
