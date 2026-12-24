# Compares the numbers in the tables of ../four-holes-tjz.tex with the output of the programs.   usage: check_paper.py DECIDE_A DECIDE_B DIRECTORY-OF-THE-TORUS-LOGS
import sys,re,os
from fractions import Fraction as Q
tex=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','four-holes-tjz.tex')).read();bad=0
def test(name,got,want):
    global bad
    ok=got==want;bad+=not ok;print('equal   ' if ok else 'DIFFERS ',name,'' if ok else (got,want))
def cells(start,n=1):                   # numbers in the cells of the n-th table row that begins with this text
    rows=[l for l in tex.split('\n') if l.startswith(start)];return [Q(x) for x in re.findall(r'(?<![\w.])-?\d*\.\d+',re.sub(r'[$\\ ]','',rows[n-1][len(start):]).replace('&',' '))]
grid='0.9 1 1.25 1.5 2 3 4 6 9 13'.split();d={};reg=[];low={}
for l in open(sys.argv[1]):
    m=re.match(r'TABLE (.*?) +(four_\S+) +(.*)$',l)
    if m:
        v=[Q(x) for x in m[3].split(' slope')[0].split()];reg.append((m[2],v));j=re.search(r'J(?:=(\S+)\.\.(\S+)|>=(\S+))',m[1])
        c=[(j[3],1)] if j[3] else [(j[1],1),(j[2],1)] if len(v)==2 else [(j[1],1),(j[1],-1),(j[2],1),(j[2],-1)]
        for k,x in zip(c,v):d[k]=max(d.get(k,x),x)
    m=re.match(r'LOWER J=(\S+) g=(\S+): E2-E0 >= (\S+)',l)
    if m:low[m[1],int(m[2])]=Q(m[3])
test('Table 1, g=1',cells('$d(J,1)$'),[d[j,1] for j in grid]);test('Table 1, g=-1',cells('$d(J,-1)$'),[d[j,-1] for j in grid[1:]])
test('Table 2, g=1',cells('$g=1$ & lower'),[low[j,1] for j in grid]);test('Table 2, g=-1',cells('$g=-1$ & lower'),[low[j,-1] for j in grid[1:]])
# upper bounds: 2E-m with the proved one-hole bound E at g=1 (Table 2 of the earlier paper), minus 4J at g=-1, and the margin m of its Table 1
one={1:Q('.2830'),2:Q('2.8810'),3:Q('5.1870')};mar={1:('.5098','1.0396','1.5258'),-1:('.3326','.5100','.5113')}
for n,g in ((1,1),(2,-1)):test('Table 2, upper, g=%d'%g,cells('& upper',n),[2*one[j]-(0 if g==1 else 4*j)-Q(m) for j,m in zip((1,2,3),mar[g])])
rows=[l for l in tex.split('\n') if re.match(r'\S.*&.*file\{four',l)];test('Table 3, rows',len(rows),len(reg))
for l,(x,v) in zip(rows,reg):
    a=l.split('&');test('Table 3, '+x,(re.search(r'file\{(.*?)\}',l)[1].replace('\\',''),[Q(z) for z in re.findall(r'\$(-?\d+\.\d{4})\$',l)]),(x,v))
b=open(sys.argv[2]).read();up=lambda z:-(-z*10**4//1)/Q(10**4);e=[Q(z) for z in re.findall(r'E1-E0 <= (\S+)',b) ];h=[Q(z) for z in re.findall(r'2E1-E0-E2 <= (\S+)',b)];e=e[:3]
m=re.search(r'E_L\(1\)-E_L\(0\)\\le(.*?)\\qquad',tex)[1];test('one hole, upper bounds',[Q(z) for z in re.findall(r'\d+\.\d+',m)],e)
test('binding energy, upper ends',[Q(z) for z in re.findall(r'\[[\d.]+,([\d.]+)\]\\ \(J=',tex)],[up(z) for z in h]);test('binding energy, lower ends',[Q(z) for z in re.findall(r'\[([\d.]+),[\d.]+\]\\ \(J=',tex)],[Q(z) for z in mar[1]])
t={}
for n in (1,2,3,4):
    for l in open(sys.argv[3]+'/test_tori_%d.log'%n):
        m=re.match(r'ED N 16 holes (\d) .* J (\S+) g (\S+) dim .* E-E0 (\S+)',l)
        if m:t[m[2],m[3],int(m[1])]=float(m[4])
for j,g in (('2','1'),('0.9','1'),('1','-1')):
    f=[t[j,g,n] for n in (1,2,3,4)];w=f+[2*f[1],f[2]+f[0]];c=cells('$J=%s$, $g=%s$'%(j,g));test('small torus J=%s g=%s'%(j,g),len(c)==6 and all(abs(float(x)-y)<=6e-5 for x,y in zip(c,w)),True)
print('RESULT',bad==0);sys.exit(0 if bad==0 else 2)
