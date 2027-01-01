"""check_paper.py [OUT]: compares the numbers of the paper with the logs in programs/logs or, if given, with the logs of verify.sh in the folder OUT (missing logs are taken from programs/logs).
If the folder kagome-spin-half-rvb of the companion paper lies next to this one, it also compares the numbers of the statements that are quoted from there."""
import sys,os,re
H=os.path.dirname(os.path.abspath(__file__)); rd=lambda *p: open(os.path.join(*p)).read(); tex=rd(H,'..','kagome-stable-phase.tex'); bad=[]; n=0
def log(k):
    for d in ([sys.argv[1]] if len(sys.argv)>1 else [])+[os.path.join(H,'logs')]:
        if os.path.exists(os.path.join(d,k+'.log')): return rd(d,k+'.log')
    raise SystemExit('no log '+k)
def ck(ok,what):
    global n; n+=1
    if not ok: bad.append(what); print('DISAGREES',what)
val=lambda c: float(re.sub(r'\$?(.*?)\\cdot10\^\{(-?\d+)\}\$?',lambda m:m[1]+'e'+m[2],c.strip()))
def same(printed,x):                                  # the printed number is x, rounded to the printed digits
    p=printed.strip(); v=val(p); mant=re.sub(r'\\cdot.*','',p.replace('$','')); dec=len(mant.split('.')[1]) if '.' in mant else 0; e=int(re.search(r'\^\{(-?\d+)\}',p)[1]) if 'cdot' in p else 0
    return abs(v-x)<=0.5000001*10.0**(e-dec)
rows={}
for l in tex[tex.index('%TABLE'):tex.index('%ENDTABLE')].split('\n'):
    if '&' in l: c=l.rstrip('\\ ').split('&'); rows[re.sub(r'[$\\ ]','',c[0])]=[x.strip() for x in c[1:]]
S=log('ltqo_spread'); C=log('constant'); G=log('ring')
for th in (0,1):
    r=rows['spread,sector(0,%d)'%th]; ck(len(r)==7,'row spread')
    for k in range(7):
        m=re.search(r'^kagome c=3 theta=%d singlet n=%d: parity 0 \[(\S+),(\S+)\]'%(th,k),S,re.M); ck(same(r[k],float(m[2])-float(m[1])) or same(r[k],float(re.search(r'^kagome c=3 theta=%d singlet n=%d: .*?spread (\S+)'%(th,k),S,re.M)[1])),'spread %d %d'%(th,k))
    r=rows['constant,vartheta=%d'%th]; ck(r[0]=='','row constant')
    for k in range(1,7): ck(same(r[k],float(re.search(r'^kagome c=3 theta=%d: comparison constant C\(n=%d\) = (\S+)'%(th,k),C,re.M)[1])),'constant %d %d'%(th,k))
for c in (2,4): ck(re.search(r'^kagome c=%d theta=0: comparison constant C\(n=1\) = inf'%c,C,re.M),'infinite constant c=%d'%c)
m=re.search(r'^kagome c=3: chains 1\.\.9: other flux, same parity: ([\d. ]+) \| other parity: ([\d. ]+)',G,re.M)
for key,g in (('overlap,otherflux',m[1]),('overlap,otherparity',m[2])):
    g=[float(x) for x in g.split()]
    for k in range(1,7): ck(abs(val(rows[key][k])-g[k-1])<=0.00051 and same(rows[key][k],g[k-1]) or abs(val(rows[key][k])-g[k-1])<=0.00005+0.5*10**-len(rows[key][k].split('.')[1]),key+' %d'%k)
Y=log('cyl'); a=Y.index('=== c = 3') if '=== c = 3' in Y else Y.index(' h=1:',Y.index(' h=1:')+5); Y3=Y[a:]
f=[float(x) for x in re.search(r'comparison constant \(one end, flux 1\), n=1\.\.5: ([\d. ]+)',Y3)[1].split()]
for p,x in zip(('18.4','2.70','1.33','1.14','1.04'),f): ck('$'+p+'$' in tex and same(p,x),'second program, constant with flux '+p)
f=[float(x) for x in re.findall(r'C of \|y\|_0\^2<=C\|y\|_1\^2 = ([\d.]+)',Y3)[:5]]
for p,x in zip(('48','1.77','1.14','1.03','1.006'),f): ck('$'+p+'$' in tex and same(p,x),'constant of Step 2 '+p)
D=log('disc'); m=re.search(r'min (\S+) max (\S+) spread',D); ck('$.153$ and $.783$' in tex and same('.153',float(m[1])) and same('.783',float(m[2])),'disc, bond'); m=re.search(r'spin 3/2 .*?min (\S+) max (\S+)',D); ck('$.029$ and $.324$' in tex and same('.029',float(m[1])) and same('.324',float(m[2])),'disc, spin 3/2')
# brute.py against ltqo.py
B=log('brute'); k=0
for m in re.finditer(r'^brute kagome c=2 (theta=\d) (\S+) +n=(\d): parity 0 \[(\S+),(\S+)\] ; parity 1 \[(\S+),(\S+)\]',B,re.M):
    g=re.search(r'^kagome c=2 %s %s +n=%s: parity 0 \[(\S+),(\S+)\] spread \S+ ; parity 1 \[(\S+),(\S+)\]'%(m[1],m[2],m[3]),S,re.M); ck(all(abs(float(m[4+i])-float(g[1+i]))<2e-9 for i in range(4)),'brute '+m[0][:40]); k+=2
ck(k==16,'16 intervals')
# statements quoted from the companion paper
Q={'thm:main':'Theorem 2.1','prop:kernel':'Proposition 2.2','cor:order':'Corollary 2.3','lem:local':'Lemma 3.1','lem:ratios':'Lemma 3.3','LT':'(4.1)','prop:red':'Proposition 4.2','P':'(5.1)','lem:ears':'Lemma 9.2','prop:circuit':'Proposition 9.3'}
cited=' '.join(re.findall(r'\\cite\[([^\]]*)\]\{Gap\}',tex))
for k,v in Q.items(): ck(v in cited,'not quoted: '+v)
K=os.path.join(H,'..','..','kagome-spin-half-rvb')
if os.path.exists(os.path.join(K,'kagome-spin-half-rvb.tex')):
    sec=th=eq=0; L={}
    for m in re.finditer(r'(\\section\{)|\\begin\{(?:theorem|lemma|proposition|corollary|remark)\}(?:\[[^\n]*?\])?(?:\\label\{([^}]*)\})?(x?)|\\begin\{(equation)\}(?:\\label\{([^}]*)\})?',rd(K,'kagome-spin-half-rvb.tex')):
        if m[1]: sec+=1; th=eq=0
        elif m[4]: eq+=1; L[m[5]]='(%d.%d)'%(sec,eq)
        else: th+=1; L[m[2]]='%d.%d'%(sec,th)
    for k,v in Q.items(): ck(L.get(k)==v.split()[-1],'companion paper: %s is %s, quoted as %s'%(k,L.get(k),v))
    f=lambda s: '$.%05d$'%-(-int(re.search(r'\\def\\%s\{(\d+)\}'%s,rd(K,'numbers.tex'))[1])//10); ck('%s and %s'%(f('fSfirst'),f('fSsecond')) in tex,'the two values for the largest window')
    print('companion paper: quoted statements compared')
else: print('companion paper: folder not found, quoted statements not compared')
print('RESULT paper numbers','agree' if not bad else 'DO NOT AGREE','(%d comparisons)'%n); sys.exit(bool(bad))
