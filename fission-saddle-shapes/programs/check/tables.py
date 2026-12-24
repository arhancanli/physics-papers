# The tables of the paper from the stored logs and surfaces. usage (in the main folder): python3 programs/check/tables.py [show]
# Table 1: B(x) = smallest interval that contains the enclosures of BOTH programs, rounded outwards; half length and radius of the waist of S_x (exact polynomials), error a5*r of the solution ball
import re,sys,json,ast,decimal
from decimal import Decimal as De
from flint import arb,ctx
ctx.prec=300; decimal.getcontext().prec=40; show='show' in sys.argv; UN=lambda v: arb(int(v[0]))*arb(2)**int(v[1]); PAPER=re.sub(r'\s+',' ',open('fission-saddle-shapes.tex').read()); miss=[]; rows=[]
def leg(c,t):   # Legendre series at an exact t
    p0,p1=arb(1),arb(t); s=c[0]*p0+c[1]*p1
    for n in range(1,len(c)-1): p0,p1=p1,((2*n+1)*arb(t)*p1-n*p0)/(n+1); s+=c[n+1]*p1
    return s
def interval(lo,hi):   # centre and half width as decimals, rounded outwards: two digits of the width
    w=(hi-lo)/2; e=w.adjusted()-1; q=De(1).scaleb(e); c=((hi+lo)/2).quantize(q); r=max(hi-c,c-lo).quantize(q,rounding=decimal.ROUND_UP); return c,r
def tex(c,r):
    e=r.as_tuple().exponent; n=int(r.scaleb(-e)); return '%s(%d)'%(format(c,'f'),n)   # 0.0223669990(52) means +-52 in the last digits
data={}; cells=[]
for i in range(10):
    c=json.load(open('data/cells/cell_%02d.json'%i)); L=[open('logs/interval/join%d_%02d.log'%(p,i)).read() for p in (1,2)]; G=[]
    for p,s in enumerate(L):
        g=re.search(r'^RESULT2? cell %02d \[(\S+), (\S+)\] OK GLUE (\{.*\})$'%i,s,re.M); assert g and 'NOT PROVED' not in s; G.append(json.loads(g[3]))
        for x,v,e in re.findall(r'(0\.\d\d): \[(\S+) \+/- ([^\]\s]+)\]',s): data.setdefault(x,{}).setdefault('B',[]).append((De(v)-De(e),De(v)+De(e)))
    S=[json.load(open('data/surfaces/%s.json'%n)) for n in c['nodes']]; xs=[UN(s['x']) for s in S]; end=[leg([UN(a) for a in s['z']],1) for s in S]; mid=[leg([UN(a) for a in s['b']],0) for s in S]; err=max(g['alpha'][4]*g['r'] for g in G)*1.001
    for x in data:
        if 'B' in data[x] and 'L' not in data[x]:
            q=arb(De(x).__str__()); w=[]
            for a in range(len(xs)):
                p=arb(1)
                for b in range(len(xs)):
                    if b!=a: p*=(q-xs[b])/(xs[a]-xs[b])
                w.append(p)
            data[x]['L']=float(sum((a*b for a,b in zip(w,end)),arb(0)).mid()); data[x]['a']=float(sum((a*b for a,b in zip(w,mid)),arb(0)).mid()); data[x]['err']=err
    f=lambda p,s: float(re.search(p,s)[1]); a,b=L; cells.append((i,)+tuple(zip(*[(f(r'residual <= (\S+),',s),f(r'sup\|residual\| <= (\d+)',s),f(r'remainder factor (\S+)',s),f(r': l=([\d.]+)|zzz',s) if s is a else f(r'Lipschitz constant ([\d.]+)',s),f(r'trial function <= -([\d.]+)' if s is a else r'trial <= -([\d.]+)',s),f(r'theta (\S+) ->',s),g['r'],g['R'],f(r'transfer loss (\S+)',s)) for s,g in ((a,G[0]),(b,G[1]))])))
T1=[]
for x in sorted(data):
    d=data[x]; assert len(d['B'])>=2; lo,hi=min(v[0] for v in d['B']),max(v[1] for v in d['B']); assert max(v[0] for v in d['B'])<=min(v[1] for v in d['B']); c,r=interval(lo,hi); assert c-r<=lo and hi<=c+r and d['err']<4e-5; d['c']=c; T1.append('$%s$ & $%s$ & $%.4f$ & $%.4f$'%(x,tex(c,r),d['L'],d['a']))
u=lambda v: ('%.0e'%(v*1.0)).replace('e-0','e-'); sci=lambda v: r'%s\e{%d}'%tuple([('%.0e'%v).split('e')[0],int(('%.0e'%v).split('e')[1])]); T2=[]
for (i,res,M,T,l,tau,th,r,R,loss),e,f_ in zip(cells,[179,183,188,194,200,208,216,224,232,240],[183,188,194,200,208,216,224,232,240,244]): [T2.append('$[%d,%d]$, %d & $%.2f$ & $%d$ & $%s$ & $%s$ & $%s$ & $%s$ & $%s$ & $%.2f$ & $%s$'%((e,f_,p+1,l[p],int(M[p]),sci(T[p]),sci(res[p]),sci(r[p]),sci(R[p]),sci(th[p]),tau[p],sci(loss[p])) )) for p in (0,1)]
T3=[]; T4=[]   # margins: smallest eigenvalue after all losses, over the cells
for p in (1,2):
    w=[]
    for i in range(10):
        v=ast.literal_eval(re.search(r'worst per family [^:]*: (\[.*?\]);' if p==1 else r'worst \([^:]*: (\{.*?\});',open('logs/interval/join%d_%02d.log'%(p,i)).read())[1]); w.append([q[2] for q in v] if p==1 else [q[1] for q in v.values()])
    T4.append('margin, program %d & '%p+' & '.join('$%.2f$'%(int(min(c)*100)/100) for c in zip(*w))+' & ')
for x in ('0.70','0.75','0.80','0.85','0.90','0.95'):
    k=x.rstrip('0') if x!='0.70' else '0.7'; I=[]
    for p in (1,2): s=open('logs/six/program%d_x%s.log'%(p,k)).read().strip().splitlines()[-1]; assert ' OK ' in s; v,e=re.search(r'B in \[(\S+) \+/- (\S+)\]',s).groups(); I.append((De(v)-De(e),De(v)+De(e)))
    lo,hi=min(v[0] for v in I),max(v[1] for v in I); assert max(v[0] for v in I)<=min(v[1] for v in I); c,r=interval(lo,hi); B=data[x]['B']; assert min(b[0] for b in B)<=hi and lo<=max(b[1] for b in B); T3.append('$%s$ & $%s$'%(x,tex(c,r)))
for name,T in (('Table 1',T1),('Table 2',T2),('Table 3',T3),('Table 4',T4)):
    for row in T:
        if show: print(name,row)
        if row not in PAPER: miss.append(name+': '+row)
print('largest error of the lengths in Table 1: %.1e'%max(d['err'] for d in data.values()))
print('RESULT tables '+('OK, %d rows of the paper agree with logs and surfaces'%(len(T1)+len(T2)+len(T3)+len(T4)) if not miss else 'FAIL, %d rows not found in the paper, first: %s'%(len(miss),miss[0])))
