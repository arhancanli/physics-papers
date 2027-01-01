"""check_paper.py [OUT] : compares every number of the tables of the paper with certificates/LIST.txt (exact fractions, rounded up) and, if the folder OUT of verify.sh is given, LIST.txt with the lines printed by the programs.
It also refuses a file numbers.tex whose values do not agree with LIST.txt."""
import sys,os,re,math
from fractions import Fraction as Fr
H=os.path.dirname(os.path.abspath(__file__)); tex=open(os.path.join(H,'..','kagome-spin-half-rvb.tex')).read(); num=open(os.path.join(H,'..','numbers.tex')).read(); bad=[]; n=0
def ck(ok,what):
    global n; n+=1
    if not ok: bad.append(what); print('DISAGREES',what)
L={}
for l in open(os.path.join(H,'certificates','LIST.txt')):
    if l.strip() and l[0]!='#': w,c,a,b=l.split()[:4]; L[w,c]=(Fr(a),Fr(b))
f=lambda x: 1-(1+x[0])/(1+x[1]); mil=lambda x: math.ceil(f(x)*10**6)            # f in millionths, rounded up
near=lambda a,b: abs(a-b)<=2                                                          # the intervals are printed with 6 digits, so the last digit of f may differ
row=lambda w: re.search(r'^\$%s_%s\$&\d+&(.*)$'%(w[0],w[1]),tex,re.M) if w!='S' else re.search(r'^\$S\$&20&(.*)$',tex,re.M)
need={'W0':(14000,14000,11100),'W1':(22000,)*3,'W2':(30000,30000,29500),'T0':(14000,14000,11100),'T1':(22000,)*3,'T2':(30000,30000,29500)}
for w in need:
    r=row(w); ck(r is not None,'row '+w)
    if not r: continue
    m=[int(x) for x in re.findall(r'\\mill\{(\d+)\}',r[1])]; ck([int(float(x)*1e6+.5) for x in re.findall(r'(?<![\d{])\.(?:\d{4})(?=&)',r[1])[:3]]==list(need[w]),'needed values '+w)
    ck(near(m[0],mil(L[w,'first'])),'%s first chain: paper %d, list %d'%(w,m[0],mil(L[w,'first']))); ck(m[0]<=need[w][0],w+' first chain below line A')
    if (w,'second') in L and len(m)>1: ck(near(m[1],mil(L[w,'second'])),'%s second chain: paper %d, list %d'%(w,m[1],mil(L[w,'second']))); ck(m[1]<=need[w][0],w+' second chain below line A')
ck(near(int(re.search(r'\\mill\{(\d+)\} \(one matrix',tex)[1]),mil(L['T0','direct'])),'T0 as one matrix')
# table of the intervals: rounded outwards to five digits
for (w,c),x in L.items():
    if c=='direct' or w=='S' or (w,c)==('T2','second'): continue
    r=re.search(r'^\$%s_%s\$&\$\[\.(\d+),\.(\d+)\]\$&(?:\$\[\.(\d+),\.(\d+)\]\$)?'%(w[0],w[1]),tex,re.M); g=(r[1],r[2]) if c=='first' else (r[3],r[4]); lo,hi=Fr(int(g[0]),10**5),Fr(int(g[1]),10**5)
    ck(lo<=x[0]<lo+Fr(1,10**5) and hi-Fr(1,10**5)<x[1]<=hi,'interval %s %s'%(w,c))
# numbers.tex
val=lambda k: re.search(r'^\\def\\%s\{([^}]*)\}'%k,num,re.M)[1]
for k,key in (('fSfirst',('S','first')),('fSsecond',('S','second')),('fTtwosecond',('T2','second'))):
    v=val(k)
    if v=='': ck(key not in L,'%s is in LIST.txt but not in numbers.tex'%k); print('open:',k); continue
    ck(key in L and near(int(v),mil(L[key])) and int(v)>=mil(L[key])-1,'numbers.tex %s = %s against LIST.txt'%(k,v))
ck(val('checkedtext') in ('no','yes'),'checkedtext')
if val('checkedtext')=='yes':
    q=[val(k) for k in ('fSfirst','fSsecond','fTtwosecond')]; ck('[[' not in re.sub(r'(?m)%.*','',num),'checkedtext is yes, but a status in numbers.tex is not filled in')
    if not q[0] and val('onechaintext')=='yes': q[0]=q[1]          # the theorem with one chain for S
    ck(all(q),'checkedtext is yes, but a number is missing')
    if all(q): ck(any(max(int(q[0]),int(q[1]))<=s_ and int(q[2])<=t_ for s_,t_ in ((43400,30000),(43800,30000),(44000,29500))),'checkedtext is yes, but no line of the theorem is reached')
# logs of verify.sh
if len(sys.argv)>1 and os.path.isdir(sys.argv[1]):
    rd=lambda q: open(os.path.join(sys.argv[1],q+'.txt')).read() if os.path.exists(os.path.join(sys.argv[1],q+'.txt')) else None
    for w in ('W0','W1','W2','T0','T1'):
        for p in ('two','one'):
            t=rd('first_%s_%s'%(p,w)); m=t and re.search(r'scale 1.0 PROVED \(rounding bounds\) E in \[-(-?[\d.]+), ([\d.]+)\] T f <= ([\d.]+)',t)
            if m and w!='T1': ck((-Fr(m[1]),Fr(m[2]))==L[w,'first'],'log first %s %s'%(p,w))
        for s,j in (('p',0),('m',1)):
            t=rd('second_%s_%s'%(w,s)); m=t and re.search(r'^RESULT CERTRUN \S+ sign ([+-])1 t (-?[\d.]+) CERTIFIED',t,re.M)
            if m: ck((Fr(m[2])==L[w,'second'][1]) if m[1]=='+' else (-Fr(m[2])==L[w,'second'][0]),'log second %s %s'%(w,s))
    for q,x in (('lineA_w5','.047943'),('lineB_w5T','.103249'),('lineC_w5T','.078666'),('lineA_A3','.049943'),('longrays_A_w5','.158709'),('longrays_A_s8','.158709'),('longrays_A_lr3','.158709'),('longrays_B_w5T','.150973'),('longrays_B_s8','.150973'),('longrays_C_w5T','.093776'),('longrays_C_s8','.093776')):
        t=rd(q)
        if t: ck(('worst -0'+x in t or 'right -0'+x in t) and '$-'+x+'$' in tex.replace(' ',''),'worst value '+q)
print('RESULT paper numbers','agree' if not bad else 'DO NOT AGREE','(%d comparisons)'%n); sys.exit(bool(bad))
