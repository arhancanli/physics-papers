# Compares the logs of the programs with each other and with every number of the paper that comes from them.
# usage: python3 check_paper.py [LOGDIR] [control]   exit status 0 only if everything agrees; with "control" one number of the paper is changed and the comparison must fail
import os, re, sys
from fractions import Fraction as F
here=os.path.dirname(os.path.abspath(__file__)); logs=sys.argv[1] if len(sys.argv)>1 else os.path.join(here,'logs')
tex=open(os.path.join(here,'..','coulomb-charge-gap.tex'),encoding='utf-8').read(); bad=[]; n=0
if sys.argv[2:]==['control']: assert tex.count('$-0.03459$')==1; tex=tex.replace('$-0.03459$','$-0.03469$')
def ok(c,what):
    global n; n+=1
    if not c: bad.append(what)
def text(t,what): ok(t in tex,'the paper does not contain %s: %s'%(what,t))
def read(name):
    s=open(os.path.join(logs,name+'.log'),encoding='utf-8').read(); ok(len(re.findall(r'^RESULT PASS',s,re.M))==1 and not re.search(r'Traceback|FAIL|Warning|\bnan\b|too large',s),'test not passed: '+name); return s
h1,h2,net,ele,pol,at,at2=[read(x) for x in ('helium_one','helium_two','network','electrostatics','polarisation','atoms','atoms_two')]
# helium: exact values against quadrature and against the text
v1=dict(re.findall(r'^VALUE (.*?) = (\S+) = ',h1,re.M)); v2=dict(re.findall(r'^VALUE (.*?) = (\S+)$',h2,re.M)); ok(set(v1)==set(v2) and len(v1)==6,'list of integrals')
for k in v1: ok(abs(float(F(v1[k]))-float(v2[k]))<2e-8,'integral '+k); a=F(v1[k]); text('%s\\tfrac{%d}{%d}'%('-' if a<0 else '',abs(a.numerator),a.denominator),'integral '+k)
r=F(re.search(r'I_0-A_0 >= (\S+) = ',h1)[1]); text('\\frac{%d}{%d}'%(r.numerator,r.denominator),'bound for helium'); ok(r==F(2187,512)-F(38,9) and abs(float(re.search(r'I_0-A_0 >= (\S+)',h2)[1])-float(r))<1e-6 and r>F(49,1000),'bound for helium')
l=re.search(r'COUPLING g=1: .*?level of the lower bound (\S+);.*?triplet s (\S+), singlet p (\S+), triplet p (\S+)',h1); lev=[float(l[1])]+[float(x)-5/9 for x in l.groups()[1:]]
for x,t in zip(lev,('-0.5535','-0.4653','-0.4292','-0.4392')): ok(abs(x-float(t))<6e-5,'level '+t); text('$'+t+'$','level')
# sizes of the constants
m=re.search(r'beta about (\S+), R about (\S+) Bohr radii, mu\^2 R\^3 about (\S+), so',net); ok(m.groups()==('1e+05','1e+07','3e+20'),'constants, screened')
m=re.search(r'eta about (\S+), beta about (\S+), eps_1 about (\S+), row sum about (\S+) .*? about (\S+) R; .*? R about (\S+) Bohr radii; .*? R about (\S+) Bohr',net); ok(m.groups()==('4e-04','21','2e-12','0.40','2e-12','4e+14','7e+17'),'constants, Coulomb')
for t in ('about $10^5$','about $10^7$ Bohr radii','about $7\\cdot10^{17}$ Bohr radii','above about $3\\cdot10^{20}$','$\\eta\\approx4\\cdot10^{-4}$, $\\beta\\approx21$ and $\\eps_1\\approx2\\cdot10^{-12}$','about $0.4\\,(\\ln M)/R$','up to about $2\\cdot10^{-12}R$','above about $4\\cdot10^{14}$ Bohr radii'): text(t,'constant')
m=re.search(r'per electron (\S+) Hartree at density (\S+)',net); ok(m.groups()==('-0.0475','0.0021'),'background'); text('density $0.0021$','background'); text('energy $-0.0475$','background')
m=re.search(r'/sqrt\(kappa\) = (\S+), must.*wins in (\d+) of (\d+)',net); ok(float(m[1])<1e-3,'models'); text('in $%s$ of $%s$ cases'%(m[2],m[3]),'control of the models')
# electrostatics and polarisation
s=re.findall(r'^SECTORS .*: (\d+) cases, smallest \(energy - bound\) r0 = (\S+), largest sum F\^2 a\^3/\(3D\) = (\S+),',ele,re.M); ok(len(s)==3 and all(float(x[1])>=-1e-9 and float(x[2])<.05 for x in s),'sectors'); text('for $%d$ random sectors'%sum(int(x[0]) for x in s),'number of sectors')
q=[float(x)/float(y) for x,y in re.findall(r'polarisation energy (\S+), bound (\S+)',pol)]; ok(len(q)==10 and .825<min(q)<.835 and .93<max(q)<.94,'polarisation')
# rows of atoms: table, figure, margins, second program
I=float(re.search(r'I = (\S+), A',at)[1]); ok(abs(I-.809)<5e-4 and 'A = 0.00000' in at,'one atom'); rows=[]
for l in at.splitlines():
    m=re.match(r'(line|circle) +spacing (\d) atoms (\d): tunnelling per atom (\S+), interaction per atom behind walls (\S+); one electron missing: with tunnelling (\S+), behind walls ([-+.\d]+)(?:; margins (\S+) (\S+))?',l)
    if m: rows.append(m.groups())
ok(len(rows)==16,'number of rows'); sci=lambda x:'%s\\cdot10^{%d}'%(('%.2e'%float(x)).split('e')[0],int(('%.2e'%float(x)).split('e')[1]))
for g,p,M,t,w,a,b,x,y in rows:
    if g=='line' and M=='3':
        text('$%s$&$%s$&$%s$&$%s$&$%s$\\\\'%(p,sci(t),sci(w),a,b),'row R=%s'%p); d=float(b)-float(a); c=re.findall(r'\(%s,([\d.e-]+)\)'%p,tex[tex.index('addplot[solid,mark=*'):tex.index('legend{tunnelling')])
        ok(len(c)==3 and abs(float(c[0])/float(t)-1)<1e-6 and abs(float(c[1])/float(w)-1)<1e-6 and abs(float(c[2])-d)<1e-7,'figure R=%s'%p)
    if x: ok(int(p)<5 or min(float(x),float(y))>0,'neutral sector lowest')
ok(any(x and float(x)<0 for *_,x,y in rows),'failure at the smallest spacing')
z={(g,p,M):a for g,p,M,t,w,a,b,x,y in rows}; e=re.findall(r'^(line|circle) +spacing (\d) atoms (\d): one electron missing: (\S+)',at2,re.M); ok(len(e)==6 and all(z[k[:3]]==k[3] for k in e),'second program for the rows of atoms')
print('comparisons',n,'differences',len(bad)); [print('  ',b) for b in bad]; sys.exit(1 if bad else 0)
