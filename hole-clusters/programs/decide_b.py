# Theorems 3, 4 and 6 with fractions, version B: own reading of the logs, no code in common with decide_a.py.   usage: decide_b.py THREE-HOLE-SUMS FOUR-HOLE-SUMS ONE-HOLE TWO-HOLES -- THREE-HOLE-LOG...
# eps1, eps2, eps3 enter as LOWER bounds, trial energies as UPPER bounds. eps(n) is jointly concave in (J,K), K=J(1+g); trial energies are affine; so corners decide.
import re,sys,math
from fractions import Fraction as Q
i=sys.argv.index('--')
def sums(fn):
    r={}
    for l in open(fn):
        m=re.match(r'SUMS (\S+) (?:.*? )?N (\d+) T (-?\d+) B (\d+) A (\d+)',l)
        if m:r[m[1]]=tuple(map(int,m.groups()[1:]))
    return r
S3,S4=sums(sys.argv[1]),sums(sys.argv[2]);tab=lambda f:[list(map(int,l.split())) for l in open(f) if not l.startswith('#')];grid=[(Q(a,1000),Q(b,10000)) for a,b in tab(sys.argv[3])];two={(Q(a,1000),g):Q(e,10000) for a,g,e in tab(sys.argv[4])};three={}
for f in sys.argv[i+1:]:
    for l in open(f):
        m=re.match(r'claim J (\d+)/1000 g (-?\d+): E3-E0 >= (-?[\d.]+)(/10000)? .*\bPROVED',l) or re.match(r'CHECK J ([\d.]+) g (-?\d+): E3-E0 >= (-?[\d.]+)() .*\bPROVED',l)
        if m and 'NOT PROVED' not in l:p=(Q(m[1])/(1000 if m[0].startswith('claim') else 1),int(m[2]));three[p]=max(three.get(p,Q(-99)),Q(m[3])/(10000 if m[4] else 1))
def chord(pts,x):
    pts=sorted(pts)
    for (a,u),(b,v) in zip(pts,pts[1:]):
        if a<=x<=b:return u+(v-u)*(x-a)/(b-a)
e1=lambda J,g:chord(grid,J)-J*(1-g)
def tr(S,n,X,J,g):N,T,B,A=S[X];return (-T+J*B/Q(2)+J*(1+g)*(4*n*N-A)/Q(4))/N
def dec(name,low,S,n,regs):
    ok=True
    for t,c in regs:
        b=max(((min(low[p]+e1(*p)-tr(S,n,X,*p) for p in c)),X) for X in S);ok&=b[0]>0;print(' ',name,t,'smallest corner %.4f'%b[0],b[1])
    return ok
J=[Q(x) for x in ('1','1.25','1.5','2','3','4','6','9','13')];box=lambda a,b,gs:[(a,g) for g in gs]+[(b,g) for g in gs]
A=dec('A',two,S3,3,[('g=1 [.9,1]',[(Q('.9'),1),(Q(1),1)])]+[('|g|<=1 [%s,%s]'%(float(a),float(b)),box(a,b,(1,-1))) for a,b in zip(J,J[1:])])
J=[Q(x) for x in ('2','2.5','3','4','6','9','13')];j0=min(p for p,h in three if h==1);B=dec('B',three,S4,4,[('g=1 [%s,2]'%float(j0),[(j0,1),(Q(2),1)])]+[('0<=g<=1 [%s,%s]'%(float(a),float(b)),box(a,b,(1,0))) for a,b in zip(J,J[1:])])
p=(Q(13),1)
for nm,low,S,n,s0 in (('A',two,S3,3,Q(11,2)),('B',three,S4,4,Q(7))):
    m,X=max((low[p]+e1(*p)-tr(S,n,X,*p),X) for X in S);N,T,b,a=S[X];sl=Q(b,2*N)+Q(4*n*N-a,2*N);print('  %s J>=13, g=1: margin %.4f at 13, slope of trial energy %.4f <= %.1f'%(nm,m,sl,s0));ok=m>0 and sl<=s0;A&=ok;B&=ok
for j in ('0.9','1','1.65','1.7','2','2.5','3','4','6','9','13'):
    j=Q(j);print('  J %s exact trial energies: eps3 <= %.4f (g=1) %.4f (g=0); eps4 <= %.4f (g=1) %.4f (g=0); empty region per hole: J'%(float(j),*[min(tr(S,n,X,j,g) for X in S) for S,n in ((S3,3),(S4,4)) for g in (1,0)]))
# D
M=300;k=[-2*math.cos(math.pi*q/(M+1)) for q in range(1,M+1)];lev=sorted(x+y for x in k for y in k);cum=[0.]
for x in lev:cum.append(cum[-1]+x)
box_=lambda j,n:(cum[n]+j*M*M)/(M*M-n);best=lambda j:min((box_(j,n),n) for n in range(0,M*M*3//4))
low=lambda T,j,g=1:chord([(a,v) for (a,h),v in T.items() if h==g],j)
D=True
for a,b,n in ((2,2.5,18780),(2.5,3,12899),(3,4,7986)):
    for j in (a,b):
        cl=(e1(Q(j),1),low(two,Q(j))/2,low(three,Q(j))/3);s=box_(j,n);D&=s+1e-6<min(cl);print('  D N_e %d J %.1f s %.4f  eps1, eps2/2, eps3/3 >= %.4f %.4f %.4f; fraction of empty sites in the box %.4f'%(n,j,s,*cl,1-n/M/M))
for j in (2.2,2.5,3,4,6,9,13):                                      # an empty region: K/2 = J per hole
    cl=(e1(Q(str(j)),1),low(two,Q(str(j)))/2,low(three,Q(str(j)))/3);D&=j<min(cl);print('  D empty region J %.1f  eps1, eps2/2, eps3/3 >= %.4f %.4f %.4f'%(j,*cl))
print('  A',A,' B',B,' D',D);print('RESULT',A and B and D);sys.exit(0 if A and B and D else 2)
