# Compares the numbers in the tables of ../three-holes-tjz.tex with the output of the programs.   usage: check_paper.py DECIDE_A DECIDE_B DIRECTORY-OF-THE-LOGS
import sys,re,os,math
from fractions import Fraction as Q
tex=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','three-holes-tjz.tex')).read();bad=0;d=sys.argv[3];A=open(sys.argv[1]).read().split('\n');B=open(sys.argv[2]).read()
def test(name,got,want):
    global bad
    ok=got==want;bad+=not ok;print('equal   ' if ok else 'DIFFERS ',name,'' if ok else (got,want))
num=lambda s:[Q(x) for x in re.findall(r'(?<![\w.])-?\d*\.?\d+',re.sub(r'[$\\ ,{}]','',s).replace('&',' '))]
def row(start,k=1):return num([l for l in tex.split('\n') if l.startswith(start)][k-1][len(start):])
low={};upp={}
for l in A:
    m=re.match(r'LOWER J=(\S+) g=(\d): E3-E0 >= (\S+) +UPPER (\S+)',l)
    if m:low[m[1],m[2]]=Q(m[3]);upp[m[1],m[2]]=Q(m[4])
J='1.65 1.7 2 2.5 3 4 6 9 13'.split();test('Table 1, number of bounds',len(low),16);up3=lambda x:Q(math.ceil(x*1000),1000)
test('Table 1, g=1, lower',row('$g=1$ & lower'),[low[j,'1'] for j in J]);test('Table 1, g=1, upper',row('& upper',1),[up3(upp[j,'1']) for j in J])
test('Table 1, g=0, lower',row('$g=0$ & lower'),[low[j,'0'] for j in J[2:]]);test('Table 1, g=0, upper',row('& upper',2),[up3(upp[j,'0']) for j in J[2:]])
T={k:[l.split() for l in A if l.startswith('TABLE '+k)] for k in 'AB'};rows=[l for l in tex.split('\n') if re.match(r'\S.*&.*file\{three',l)],[l for l in tex.split('\n') if re.match(r'\S.*&.*file\{four',l)]
for k,r in zip('AB',rows):
    test('Table '+k+', number of rows',len(r),len(T[k]))
    for l,t in zip(r,T[k]):test('Table %s, %s'%(k,t[2]),(re.search(r'file\{(.*?)\}',l)[1].replace('\\',''),[Q(z) for z in re.findall(r'\$(-?\d+\.\d{4})\$',l)]),(re.sub(r'\.txt$','',t[3]),[Q(z) for z in (t[4:5] if t[2]=='J>=13' else t[4:])]))
sl=[Q(t[t.index('slope')+1]) for k in 'AB' for t in T[k] if 'slope' in t];m=re.search(r'grow by at most \$([\d.]+)\$ and \$([\d.]+)\$',tex);test('slopes',[Q(m[1]),Q(m[2])],sl)
R=[re.match(r'HOLE-RICH electrons (\d+) J=(\S+): s <= (\S+), .*>= (\S+) (\S+) (\S+)',l) for l in A];R=[m for m in R if m]
s={(m[1],m[2]):Q(m[3]) for m in R};e={m[2]:[Q(m[k]) for k in (4,5,6)] for m in R};m=re.search(r'\$s\(J\)\$ & (.*?) & \$J\$',tex)[1]
test('s(J)',num(re.sub(r'from|to',' & ',m)),[s['18780','2'],s['18780','2.5'],s['12899','2.5'],s['12899','3'],s['7986','3'],s['7986','4']])
for k,z in enumerate(('one hole','two holes','three holes')):test('energy per hole, '+z,row('%s &'%('$\\eps_L(1)\\ge$','$\\eps_L(2)/2\\ge$','$\\eps_L(3)/3\\ge$')[k]),[e[j][k] for j in '2 2.5 3 4 6 9 13'.split()])
test('smallest margin',Q(re.search(r'margins, which are at least \$([\d.]+)\$',tex)[1])<=min(min(e[m[2]])-Q(m[3]) for m in R),True)
m=re.search(r'proof needs \$\\eps_L\(3\)>([\d.]+)\$ there, and we have \$([\d.]+)\$',tex);t=T['B'][0];test('the tight place',(Q(m[2]),Q(m[1])),(low['1.65','1'],low['1.65','1']-Q(t[4])))
f={}
for n in (1,2,3,4):
    for l in open(d+'/test_tori_%d.log'%n):
        m=re.match(r'4x4 n (\d) .* J (\S+) g 1 .*= (\S+)',l)
        if m:f[m[2],n]=float(m[3])
for j in ('1.7','2'):
    x=[f[j,n] for n in (1,2,3,4)];x+=[x[1]+x[0],x[2]+x[0]];c=[float(z) for z in row('$J=%s$ &'%j)];test('small torus J=%s'%j,len(c)==6 and all(abs(a-b)<=1.1e-4 for a,b in zip(c,x)),True)
fn=os.path.join(d,'..','functions');n=[];ext=0
for z in sorted(os.listdir(fn)):
    k=0
    for l in open(os.path.join(fn,z)):
        if ';' in l:
            k+=1;p=[tuple(map(int,q.split(','))) for q in re.findall(r'-?\d+,-?\d+',l)]
            for a in range(8):                                      # the hole that is lowest in the lexicographic order depends on the symmetry
                t=lambda p:tuple((-1 if a>>i&1 else 1)*p[(i+(a>>2))%2] for i in (0,1));r=list(map(t,p));o=min(r[:3]);ext=max(ext,max(abs(x-o[0])+abs(y-o[1]) for x,y in r))
    n.append(k)
m=re.search(r'with between \$(\d+)\$ and \$(\d+)\$ members',tex);test('size of T',(int(m[1]),int(m[2])),(min(n),max(n)));m=re.search(r'lie within distance \$(\d+)\$.*?within distance \$(\d+)\$',tex,re.S);test('extent of T',(int(m[1]),int(m[2])),(ext,ext+2))
m=re.search(r'no difference in \$([\d\\,]+)\$ hops',tex);test('hops compared',int(re.sub(r'\D','',m[1])),sum(map(int,re.findall(r'hops (\d+), signs different from the rule 0',open(d+'/sums_b.log').read()))))
print('RESULT',bad==0);sys.exit(0 if bad==0 else 2)
