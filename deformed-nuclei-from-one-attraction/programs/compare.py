# Compares stored or new outputs with the numbers printed in the paper.  usage: python3 -I -B compare.py LOGDIR [control]      exit code 0: everything agrees
import glob, os, re, sys, math
from fractions import Fraction as Fr
from itertools import combinations_with_replacement
here=os.path.dirname(os.path.abspath(__file__)); L=sys.argv[1]; ctl=sys.argv[2] if len(sys.argv)>2 else ''; tex=open(glob.glob(os.path.join(here,'..','*.tex'))[0]).read(); bad=count=0
def ok(name,c,info=''):
    global bad,count
    count+=1
    if not c: bad+=1; print('WRONG:',name,info)
def rd(n):
    s=open(os.path.join(L,n+'.log')).read(); ok(n+' finished',re.search(r'^RESULT (done|ALL PASS)',s,re.M) and 'FAIL' not in s and 'Traceback' not in s); return s
lg={n:rd(n) for n in 'pshell second_route weak_well strong_limit one_nucleon one_nucleon_exact neon higher_shells sd_exact shapes'.split()}
# Table 1 from formulas (1.3)-(1.5) of the paper, from the log and from the text
def Mc(n,t):
    al=11/32-77*t/48-21*t*t/32; be=5/64-71*t/96+69*t*t/64; ch=1/8+t/3+35*t*t/36+t**3+9*t**4/8; nu=(n-1)/2; dc=nu/2*(math.sqrt((al-be)**2+ch)-al-be); sg=-1 if ctl=='wrong_exchange_sign' else 1
    d=lambda M:3/16*((4-5*M)*(1+7*t)+sg*(5*M-1)*(1-7*t)); return d(0)-dc, (d(0)-dc)/(d(0)-d(1))
rows={int(m[1]):[float(x) for x in m[2].split('&')] for m in re.finditer(r'^\$A=(1[89]|20)\$ & (.*?)\\\\',tex,re.M)}; ok('Table 1 found',len(rows)==3)
for A,r in rows.items():
    m=re.search(r'n=%d, A=%d:\s+(.*)'%(A-16,A),lg['sd_exact']); lo=[x for x in m[1].split()][1:]
    for a,x,y in zip((.5,.7,1,1.4,2,3,math.inf),r,lo):
        t=1. if a==math.inf else a*a/(a*a+2); ok(f'M_c A={A} a={a}',abs(Mc(A-16,t)[1]-x)<6e-5 and abs(float(y)-x)<6e-5,(Mc(A-16,t),x,y))
for n in (2,3,4): ok('long range',Mc(n,1.)[1]-(19-3*(n-1))/35<1e-12)
ok('A=20 in the abstract',abs(Mc(4,1/3)[1]-.46)<.005 and '$0.46$' in tex); ok('a=0.25',all(Mc(n,.0625/2.0625)[1]>1 for n in (2,3,4)))
ok('polynomials',all(x in lg['sd_exact'] for x in ('+3/16*t^0 +21/16*t^1','+3/16*t^0 -21/16*t^1','+11/32*t^0 -77/48*t^1 -21/32*t^2','+5/64*t^0 -71/96*t^1 +69/64*t^2','+1/8*t^0 +1/3*t^1 +35/36*t^2 +1*t^3 +9/8*t^4','-27/64*t^0 -147/32*t^1 -567/64*t^2','-27/64*t^0 +105/32*t^1 -567/64*t^2')))
ok('n=8..20 proved',re.search(r'PASS pure attraction: no round minimiser for n = \[8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20\]',lg['sd_exact'])); ok('round for every range',lg['sd_exact'].count('is the only winner for EVERY range')==3)
ks=re.search(r'k = ([\d/ ]+)$',re.search(r'PASS lower bounds c.*',lg['sd_exact'])[0]); ok('k at most 0.43, 16 intervals',ks and len(ks[1].split())==16 and max(Fr(x) for x in ks[1].split())==Fr(43,100))
ok('search near M_c',lg['shapes'].count('below ROUND above prolate')==3)
# Table 2
T={}
for l in lg['shapes'].splitlines():
    if l.startswith('TABLE'): k=tuple(float(x) for x in re.findall(r'=(\S+)',l)[:2]); T[k]=[]
    else:
        m=re.match(r'  n=\s*(\d+) A=\d+ (\S+).*?gamma=\s*(\S+)',l)
        if m: T[k].append({'ROUND':'R','prolate':0.,'oblate':60.}.get(m[2],m[3] if m[3]=='--' else float(m[3] if m[3]!='--' else 0)))
tb=re.findall(r'^(0(?:\.6)?) & (0\.5|1|2) & (.*?)\\\\',tex,re.M); ok('Table 2 found',len(tb)==6)
for M,a,r in tb:
    for i,x in enumerate(r.split(' & ')):
        if x=='--': continue
        y=T[float(M),float(a)][i]; z={'P':0.,'O':60.,'R':'R'}[x] if x in 'POR' else float(x); ok(f'Table 2 M={M} a={a} A={17+i}',(z==y) if 'R' in (z,y) else abs(z-y)<=(.51 if x not in 'PO' else .61),(x,y))
g=T[.6,1.]; ok('cigar side 18-27, disc side 28-38',all(x<30 for x in g[1:11]) and all(x>30 for x in g[11:22]))
# p shell: levels, functional, one nucleon
top=lambda n,s: sorted({(4*sum(j-i for i,x in enumerate(f) for j in range(x))-Lq*(Lq+1))*s for f in [(a,b,n-a-b) for a in range(5) for b in range(a+1) if 0<=n-a-b<=b] for Lq in LL(f)},reverse=True)
def LL(f):
    l,m=max(f[0]-f[1],f[1]-f[2]),min(f[0]-f[1],f[1]-f[2]); o=[]
    for K in range(m,-1,-2): o+=list(range(l,-1,-2)) if K==0 else list(range(K,K+l+1))
    return o
s=-1 if ctl=='repulsion' else 1; ok('first levels of A=8 above the ground state: 6 and 18',[top(4,s)[0]-x for x in top(4,s)[:3]]==[0,6,18],top(4,s)[:3])
ok('levels',lg['pshell'].count('S=T=0 levels [0, 6, 20, 24, 30]')==2 and lg['second_route'].count('L=2 at 6, first other diagram at 18')==2); ok('moments',all(x in lg['pshell'] for x in ('= -1*22/7','= 1*22/7','<tr q^2> = 56/3, <tr q^3> = 308/9')))
F=lambda *m:2*sum(x*x for x in m)-sum(sum(1 for x in m if x>q)**2 for q in range(4))-sum(m)
for n,m in {2:(2,),3:(3,),4:(4,),5:(4,1),6:(4,2)}.items(): ok(f'F n={n}',Fr(5*n*n,12)+n<F(*m) and F(*m)=={2:4,3:12,4:24,5:22,6:24}[n])
S=re.search(r'round = 1/3\): (.*)',lg['one_nucleon'])[1]; ok('p_1/2 is round',(S=='[[0.333333, 0.0, 0.0], [0.0, 0.333333, 0.0], [0.0, 0.0, 0.333333]]')!=(ctl=='half_state')); ok('one nucleon and one hole',lg['one_nucleon_exact'].count('PASS occupied')==4 and all(min(float(x) for x in re.findall(r'\d\.\d+e[-+]\d+',l)[:4])>0 for l in lg['one_nucleon'].splitlines() if re.match(r'\s+\d+\.\d\d ',l)))
q=lambda k:Fr(1,4)-Fr(3,2)*k+(Fr(19,8)-Fr(3,128))*k*k; ok('(4.4)',Fr(9,4)<4*Fr(1,4)*(Fr(19,8)-Fr(3,128)) and q(Fr(1,3))>0)
# explicit strengths, strong limit, A=20
W=lg['weak_well'].split('A=12')
def iv(part,G): m=re.search(r'all 0<g<=%s: .*ratio in \[([\d.]+),([\d.]+)\], E4>E2 (\w+), all other states of the sector above (\w+)'%G,part); return float(m[1]),float(m[2]),m[3]==m[4]=='True'
ok('A=8',iv(W[0],'1/100')==(3.2530,3.4168,True) and iv(W[0],'1/25')[2] and '3.2530' in tex and '3.4168' in tex); ok('A=12',iv(W[1],'1/200')==(3.2109,3.4632,True) and iv(W[1],'1/60')[2] and '[3.2109,3.4632]' in tex)
gp=[float(x) for x in re.findall(r'first gap ([\d.]+)',lg['strong_limit'])]; pr=[float(x) for x in re.search(r'it is \$([\d.]+)\$, \$([\d.]+)\$, \$([\d.]+)\$, \$([\d.]+)\$',tex).groups()]; ok('gaps',len(gp)==4 and all(abs(x-y)<6e-5 for x,y in zip(gp,pr)),(gp,pr))
ne={(m[1],m[2]):float(m[3]) for m in re.finditer(r'a=(\S+) M=(\S+): ground state L=0  E4/E2 ([\d.]+)',lg['neon'])}; ok('A=20 ratios',round(ne['inf','0.0'],2)==2.22 and round(ne['1','0.0'],2)==2.01 and round(ne['1','0.6'],2)==2.69 and '2.01 / 2.69' in tex)
hs=lg['higher_shells']; ok('higher shells',all(l.count('round')==2 for l in hs.splitlines() if re.match(r'N=[246] M=0.0',l)) and all(l.count('prolate')==2 for l in hs.splitlines() if re.match(r'N=[135] M=0.0',l)))
ok('measured ratios',all(f'{x:.2f}'==y for x,y in ((11.350/3.030,'3.75'),(14.079/4.43982,'3.17'),(4.2477/1.633674,'2.60'),(4.43982/3.030,'1.47'))) and abs(11/7*1.65**2-4.3)<.05)
print(count,'comparisons,',bad,'wrong'); sys.exit(1 if bad else 0)
