# checks the files seq_*.txt written by sequence.sh: cover of the mass interval, links between neighbouring cells, global bounds.  Exact rationals.
import sys,glob
from fractions import Fraction as Q
lo,hi=Q(sys.argv[2]),Q(sys.argv[3]); cells=[]
for f in sorted(glob.glob(sys.argv[1])):
    for l in open(f):
        w=l.split()
        if w[0]=='CELL': c={'M0':Q(float(w[1])),'t':Q(float(w[2])),'cc':int(w[3]),'box':Q(w[4])*Q(999,1000)}; cells.append(c)
        else: c[w[0]]=(Q(w[1])*Q(1001,1000),[Q(float(x)) for x in w[2:]])   # printed with 4 digits: 0.1 per cent more
# a second set of files with a larger box (uniqueness) may be given as 5th argument: same cells, centres compared
if len(sys.argv)>5:
    B={}
    for f in sorted(glob.glob(sys.argv[5])):
        for l in open(f):
            w=l.split()
            if w[0]=='CELL': c={'box':Q(w[4])*Q(999,1000)}; B[(float(w[1]),float(w[2]))]=c
            else: c[w[0]]=(Q(w[1])*Q(1001,1000),[Q(float(x)) for x in w[2:]])
    miss=0
    for c in cells:
        d=B.get((float(c['M0']),float(c['t'])))
        if d is None or 'lnL' not in d: miss+=1; continue
        s=max(sum(abs(x-y) for x,y in zip(c[k][1],d[k][1])) for k in ('lnPc','lnTc','lnR','lnL'))
        if s+c['box']<d['box']: c['box']=d['box']-s
    print('cells without a partner in the second set:',miss)
cells.sort(key=lambda c:c['M0']); bad=0; a=lambda c:c['M0']-c['t']; b=lambda c:c['M0']+c['t']
def ev(p,m):
    v=Q(0)
    for x in reversed(p[1]): v=v*m+x
    return v
def rng(p,ma=Q(-1),mb=Q(1),n=8):          # enclosure of polynomial +- error on [ma,mb]
    L,H=None,None
    for i in range(n):
        x=ma+(mb-ma)*i/n;y=ma+(mb-ma)*(i+1)/n;m=(x+y)/2;w=(y-x)/2;T=max(abs(x),abs(y)); v=ev(p,m); r=p[0]+w*sum((j*abs(q)*T**(j-1) for j,q in enumerate(p[1]) if j),Q(0))
        L=v-r if L is None else min(L,v-r);H=v+r if H is None else max(H,v+r)
    return L,H
U=('lnPc','lnTc','lnR','lnL')
allc=cells;cells=[]                        # a cell inside its predecessor (the sharp onset cell) is used for the onset only
for c in allc:
    if cells and b(c)<=b(cells[-1]): INNER=c
    else: cells.append(c)
print('cells',len(cells),'radiative centre',sum(1-c['cc'] for c in cells),'convective core',sum(c['cc'] for c in cells))
if not(a(cells[0])<=lo and b(cells[-1])>=hi): print('END NOT COVERED');bad+=1
for c,d in zip(cells,cells[1:]):
    if not a(d)<b(c): print('GAP',float(b(c)),float(a(d)));bad+=1;continue
    m=(a(d)+b(c))/2; mc=(m-c['M0'])/c['t'];md=(m-d['M0'])/d['t']
    e={k:abs(ev(c[k],mc)-ev(d[k],md)) for k in U}   # the star of cell c lies in the uniqueness box of cell d, in all four numbers, or the other way round
    if not(all(e[k]+c[k][0]<d['box'] for k in U) or all(e[k]+d[k][0]<c['box'] for k in U)): print('LINK',float(m),{k:float(x) for k,x in e.items()});bad+=1
G={}
def add(n,v,M):
    g=G.setdefault(n,[v[0],M,v[1],M])
    if v[0]<g[0]: g[0],g[1]=v[0],M
    if v[1]>g[2]: g[2],g[3]=v[1],M
for c in cells:
    M=float(c['M0']); ma=max(Q(-1),(lo-c['M0'])/c['t']);mb=min(Q(1),(hi-c['M0'])/c['t']); r=lambda p:rng(p,ma,mb)
    e,p=c['dlnL']; q=[Q(0)]*(len(p)+1)
    for j,x in enumerate(p): q[j]+=x*c['M0'];q[j+1]+=x*c['t']
    c['k']=(e*(c['M0']+c['t']),q); add('k = dlnL/dlnM',r(c['k']),M); add('dlnR/dM',r(c['dlnR']),M); add('dlnTc/dM',r(c['dlnTc']),M); add('dlnPc/dM',r(c['dlnPc']),M)
    te=((c['dlnL'][0]+2*c['dlnR'][0])/4,[(x-2*y)/4 for x,y in zip(c['dlnL'][1],c['dlnR'][1])]); add('dlnTeff/dM',r(te),M)
    for k in U: add('error '+k,(Q(0),c[k][0]),M)
    add('radius of uniqueness (box)',(c['box'],c['box']),M); g=r(c['g0'])
    if c['cc'] and not g[0]>0: print('core cell with g0<=0',M);bad+=1
    if not c['cc'] and not g[1]<0: print('  onset inside the cell',float(a(c)),float(b(c)),'g0 in',float(g[0]),float(g[1]),' dg0/dM in',*map(float,r(c['dg0']))); bad+= not r(c['dg0'])[0]>0; ON=c
for n,g in G.items(): print('%-28s min %.9g (M=%.4f)  max %.9g (M=%.4f)'%(n,float(g[0]),g[1],float(g[2]),g[3]))
# zero of g0 in the onset cell: monotone, so bisection with the error
try:
    c=INNER if 'INNER' in globals() else ON;s=[Q(-1),Q(1)]; e=c['g0'][0]
    f=lambda sg:(lambda A,B:[ (A:=(A+B)/2) if ev(c['g0'],(A+B)/2)+sg*e<0 else (B:=(A+B)/2) for _ in range(45)][-1])(Q(-1),Q(1))
    m1,m2=c['M0']+c['t']*f(1),c['M0']+c['t']*f(-1); d=rng(c['dg0']);x=rng(c['gx'])
    print('ONSET M* in [%.12f, %.12f]   d(r_c^2)/dM at M*+ in [%.6g, %.6g] Rsun^2/Msun'%(float(m1),float(m2),float(-d[0]/x[0]),float(-d[1]/x[1])))
    m=(( m1+m2)/2-c['M0'])/c['t']; import math
    print('at M*: L=%.9f R=%.9f Tc=%.2f k=%.6f+-%.1e'%(math.exp(ev(c['lnL'],m)),math.exp(ev(c['lnR'],m)),math.exp(ev(c['lnTc'],m)),ev(c['dlnL'],m)*(m1+m2)/2,c['dlnL'][0]*2))
except NameError: pass
def ratio(T):                              # eps_CNO/eps_pp at the centre, increasing in T
    import math; h=(T/1e6)**(1/3); g=(.0123,.0109,.0009,.0027,-.00778,-.000149); q=lambda i:1+g[i]*h+g[i+1]*h*h+g[i+2]*h**3
    return 8.67e27*.70*.01/(2.38e6*.49)*q(3)/q(0)*__import__('math').exp((33.80-152.28)/h)
if lo<=1.0 and hi>=Q("1.32"):
    import math; f=lambda M:[ratio(math.exp(ev(c['lnTc'],(M-c['M0'])/c['t']))) for c in cells if a(c)<=M<=b(c)][0]
    A,B=lo,hi
    for _ in range(45):
        m=(A+B)/2
        if f(m)<1: A=m
        else: B=m
    print('central eps_CNO/eps_pp: M=0.70 %.3g, M=1 %.3g, onset %.4f, M=1.40 %.4f; %s'%(f(lo),f(Q(1)),f(Q('1.31839636')),f(hi),'equal at M=%.6f'%float(A) if f(hi)>1 else 'below 1 on the whole interval'))
if len(sys.argv)>4 and sys.argv[4]:
    print(' M      L            R            Tc           Pc            k=dlnL/dlnM  errors(lnL)')
    import math
    for t in sys.argv[4].split(','):
        M=Q(t)
        for c in cells:
            if a(c)<=M<=b(c): m=(M-c['M0'])/c['t']; print('%.4f %.10f %.10f %.4f %.8e %.6f+-%.1e %.1e %s'%(float(M),*[math.exp(ev(c[k],m)) for k in ('lnL','lnR','lnTc','lnPc')],ev(c['k'],m),c['k'][0],c['lnL'][0],'r_c=%.5f'%math.exp(ev(c['lnxc'],m)/2) if c['cc'] else '')); break
print('RESULT',bad==0,'check_cells [%s,%s]'%(sys.argv[2],sys.argv[3]))
