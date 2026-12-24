# Theorems 3 to 6 with fractions, version A.     usage: decide_a.py THREE-HOLE-SUMS LOG-WITH-THREE-HOLE-BOUNDS... [without=J:g] [lower=NUMBER]
# eps(n) = E(n)-E(0) enters with n = 1, 2, 3 as LOWER bounds, the trial energies as UPPER bounds. eps(n) is jointly concave in (J,K), K = J(1+g), and trial energies are affine.
# So a difference that is positive at the corners of a region is positive inside. All printed margins are rounded down.
import re,sys,os,math
from fractions import Fraction as Q
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'inputs');A=[z for z in sys.argv[1:] if '=' not in z];opt=dict(z.split('=') for z in sys.argv[1:] if '=' in z);bad=0
rows=lambda f:[l.split() for l in open(os.path.join(D,f)) if l[0]!='#']
one=[(Q(int(a),1000),Q(int(b),10000)) for a,b in rows('one_hole.txt')];two={(Q(int(a),1000),int(g)):Q(int(e),10000) for a,g,e in rows('two_holes.txt')};three={}
def sums(f):
    r={}
    for l in open(f):
        m=re.match(r'SUMS (\S+?)(?:\.txt)? .*?N (\d+) T (-?\d+) B (\d+) A (\d+)',l)
        if m:r[m[1]]=tuple(map(int,m.groups()[1:]))
    return r
S3=sums(A[0]);S4=sums(os.path.join(D,'four_hole_sums.txt'))
for f in A[1:]:
    for l in open(f):
        m=re.match(r'claim J (\d+)/1000 g (-?\d+): E3-E0 >= (-?\d+)/10000 .* PROVED',l);n=re.match(r'claim J (\d+)/1000 g (-?\d+): E3-E0 >= (-?\d+\.\d+) .* PROVED',l);c=re.match(r'CHECK J (\S+) g (-?\d+): E3-E0 >= (\S+) .* PROVED',l)
        if 'NOT PROVED' in l:continue
        if m:p,v=(Q(int(m[1]),1000),int(m[2])),Q(int(m[3]),10000)
        elif n:p,v=(Q(int(n[1]),1000),int(n[2])),Q(n[3])
        elif c:p,v=(Q(c[1]),int(c[2])),Q(c[3])
        else:continue
        three[p]=max(three.get(p,v),v)-Q(opt.get('lower','0'))
if 'without' in opt:j,g=opt['without'].split(':');three.pop((Q(j),int(g)),None);two.pop((Q(j),int(g)),None)
def E1(J,g):
    for (a,x),(b,y) in zip(one,one[1:]):
        if a<=J<=b:return x+(y-x)*(J-a)/(b-a)-J*(1-g)              # chord of a concave function; one hole has no neighbouring pair, so g enters only by -J(1-g)
def trial(S,n,X,J,g):N,T,B,a=S[X];return (-T+J*B/2+J*(1+g)*(4*n*N-a)/4)/Q(N)
def dn(x):return '%.4f'%(math.floor(x*10**4)/1e4)
def up(x):return '%.4f'%(math.ceil(x*10**4)/1e4)
def region(tag,low,S,n,name,c):
    global bad
    if any(p not in low for p in c):print('MISSING BOUND',tag,name);bad+=1;return
    f=lambda X:min(low[p]+E1(*p)-trial(S,n,X,*p) for p in c);X=max(sorted(S),key=f);bad+=f(X)<=0
    print('TABLE',tag,name,X,' '.join(dn(low[p]+E1(*p)-trial(S,n,X,*p)) for p in c),'' if f(X)>0 else 'margin not positive')
def tail(tag,low,S,n,slope):                                       # g = 1, J >= 13: eps(n-1)+eps(1) grows at least with this slope, the trial energy at most with the printed one
    global bad
    p=(Q(13),1)
    if p not in low:print('MISSING BOUND',tag,'J>=13');bad+=1;return
    X=min(sorted(S),key=lambda X:trial(S,n,X,*p));N,T,B,a=S[X];s=(Q(B,2)+Q(4*n*N-a,2))/N;m=low[p]+E1(*p)-trial(S,n,X,*p);bad+=not(m>0 and s<=slope);print('TABLE',tag,'J>=13',X,dn(m),'slope',up(s),'<=',float(slope))
q=lambda s:[Q(z) for z in s.split()];st=lambda x:('%f'%float(x)).rstrip('0').rstrip('.')
G=q('1 1.25 1.5 2 3 4 6 9 13');region('A',two,S3,3,'0.9..1',[(Q('0.9'),1),(Q(1),1)])
for a,b in zip(G,G[1:]):region('A',two,S3,3,st(a)+'..'+st(b),[(a,1),(a,-1),(b,1),(b,-1)])
tail('A',two,S3,3,Q(11,2))
low4=min(p[0] for p in three if p[1]==1) if three else Q(2);G=q('2 2.5 3 4 6 9 13');region('B',three,S4,4,st(low4)+'..2',[(low4,1),(Q(2),1)])
for a,b in zip(G,G[1:]):region('B',three,S4,4,st(a)+'..'+st(b),[(a,1),(a,0),(b,1),(b,0)])
tail('B',three,S4,4,Q(7))
for g in (1,0):
    for (j,h),v in sorted(three.items()):
        if h==g:
            u=min(trial(S3,3,X,j,g) for X in S3);bad+=u<v;print('LOWER J=%s g=%d: E3-E0 >= %s   UPPER %s'%(st(j),g,dn(v),up(u)))
# Theorem 6: boxes of 300 x 300 sites with n electrons of one spin at g = 1 (the sum of the levels in floating point), or an empty region (n = 0)
M=300;k=[-2*math.cos(math.pi*j/(M+1)) for j in range(1,M+1)];lev=sorted(x+y for x in k for y in k)
def E2(J):
    z=sorted(j for j,g in two if g==1)
    for a,b in zip(z,z[1:]):
        if a<=J<=b:return two[a,1]+(two[b,1]-two[a,1])*(J-a)/(b-a)
def E3(J):
    z=sorted(j for j,g in three if g==1)
    for a,b in zip(z,z[1:]):
        if a<=J<=b:return three[a,1]+(three[b,1]-three[a,1])*(J-a)/(b-a)
for n,js in ((18780,'2 2.5'),(12899,'2.5 3'),(7986,'3 4'),(0,'2.2 2.5 3 4 6 9 13')):
    e=math.fsum(lev[:n])
    for J in q(js):
        s=(e+float(J)*M*M)/(M*M-n);v=[E1(J,1),E2(J)/2,(E3(J) or Q(-99))/3] if three else [Q(-99)];ok=s+1e-6<min(v);bad+=not ok
        print('HOLE-RICH electrons %d J=%s: s <= %s, one, two, three holes: energy per hole >= %s %s'%(n,st(J),'%.4f'%(math.ceil(s*1e4-1e-6)/1e4),' '.join(dn(x) for x in v),'' if ok else 'margin not positive'))
print('RESULT',bad==0);sys.exit(0 if bad==0 else 2)
