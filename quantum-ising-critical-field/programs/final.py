# Last step, exact rational arithmetic: the four inequalities behind the theorem, for each program.  usage: final.py LOG [LOG ...]
import re, sys
from fractions import Fraction as Q
t='\n'.join(open(f).read() for f in sys.argv[1:]); If,I3=Q('1.0757'),Q('0.45536')
for k in ('I_f','I_3'):
    for r in (1,2): print(f"integral {k}, route {r}:", 'PROVED' if re.search(rf'route {r}: {k} [^\n]*: PROVED',t) else 'MISSING')
def order(P,name,g): # (1+2p+q)^2 > g x I_f^2 (d=2), 1 > g x I_3^2 (d=3)
    m=re.search(rf'^{P} {name}@{g} E0 [^\n]*?X<= (\S+)((?: +G>= \S+)*)',t,re.M)
    if not m: return None
    x=Q(m[1]); G=[Q(v) for v in re.findall(r'G>= (\S+)',m[2])]; l,I=(1+2*G[0]+G[1],If) if name.startswith(('sq','pl')) else (Q(1),I3); return l,Q(g)*x*I*I,l*l>Q(g)*x*I*I
ok=True
for P in ('P1','P2'):
    for name,g in (('square25','2.79'),('ball25','5.01')):
        r=order(P,name,g); ok&=bool(r and r[2]); print(f"{P} {name} g={g}:", 'MISSING' if r is None else f"left {float(r[0]):.6f}, right {float(r[1])**.5:.6f}: "+('ORDER PROVED' if r[2] else 'no conclusion'))
    for name,g in (('square25','3.249'),('cube25','5.39')):
        m=re.search(rf'^{P} {name}@{g} E0 [^\n]*flowcut<= (\S+)',t,re.M); r=m and Q(m[1])<1; ok&=bool(r); print(f"{P} {name} g={g}:", 'MISSING' if not m else f"flow with cut <= {m[1]}: "+('DISORDER PROVED' if r else 'no conclusion'))
ok&=all(re.search(rf'route {r}: {k} [^\n]*: PROVED',t) for k in ('I_f','I_3') for r in (1,2))
print('THEOREM: 2.79 < g_c < 3.249 (d=2), 5.01 < g_c < 5.39 (d=3):', 'ALL INEQUALITIES HOLD' if ok else 'NOT PROVED')
