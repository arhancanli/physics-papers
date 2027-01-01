"""enter_numbers.py LOG.. : reads the final lines of the last runs and writes ../numbers.tex and the lines of certificates/LIST.txt. Nothing is typed by hand.
  first chain, S   : RESULT joinS rows 54 legs 20 E/T in [a, b] f <= x CERTIFIED by program TWO (all sectors, both signs)      (output of first/joinS.py)
  second chain, S  : RESULT CERTCONV S0:3 -E/T <= t CERTIFIED   and   RESULT CERTCONV S0:3 E/T <= t CERTIFIED
  second chain, T_2: RESULT CERTT T2 sign p -E/T <= t CERTIFIED both halves, all sectors   and the same with sign m E/T
Runs for a part of the sectors do not match these patterns. Printed values of t are rounded to six digits; half a unit is added before f is computed, f is rounded up.
\\checkedtext stays "no": it is changed by hand after a fresh reader has gone through the final text."""
import sys,os,re,math
from fractions import Fraction as Fr
H=os.path.dirname(os.path.abspath(__file__)); t='\n'.join(open(x,errors='replace').read() for x in sys.argv[1:]); got={}
def refuse(why): print('RESULT REFUSED:',why,'| nothing was written'); sys.exit(2)
def sane(a,b,x,what):                                      # the printed f must follow from the printed interval (six digits each: 3 millionths of room)
    if not (-1<a<=b<1): refuse('%s: no interval [%s, %s]'%(what,float(a),float(b)))
    v=1-(1+a)/(1+b)
    if abs(x-v)>Fr(3,10**6): refuse('%s: f <= %.6f does not follow from the interval, which gives %.6f'%(what,float(x),float(v)))
    return a,b,max(x,Fr(math.ceil(v*10**6),10**6))
m=re.findall(r'^RESULT joinS rows 54 legs 20 E/T in \[(-?[\d.]+), (-?[\d.]+)\] f <= (-?[\d.]+) CERTIFIED',t,re.M)
for a,b,x in m: sane(Fr(a),Fr(b),Fr(x),'S, first chain')
if m: a,b,x=min(m,key=lambda q:Fr(q[2])); got['S','first']=sane(Fr(a),Fr(b),Fr(x),'S, first chain')
def pair(p,q,key):
    a=re.findall(p,t,re.M); b=re.findall(q,t,re.M)
    if a and b:
        a,b=min(map(Fr,a)),min(map(Fr,b)); h=Fr(1,2*10**6); f=1-(1-(a+h))/(1+(b+h)); got[key]=sane(-a,b,Fr(math.ceil(f*10**6),10**6),', '.join(key)+' chain')
N=r'(-?[\d.]+)'
pair(r'^RESULT CERTCONV S0:3 -E/T <= %s CERTIFIED'%N,r'^RESULT CERTCONV S0:3 E/T <= %s CERTIFIED'%N,('S','second'))
pair(r'^RESULT CERTT T2 sign p -E/T <= %s CERTIFIED both halves, all sectors'%N,r'^RESULT CERTT T2 sign m E/T <= %s CERTIFIED both halves, all sectors'%N,('T2','second'))
ENDS={'S':('.01119','.04081'),'T2':('.01471','.03678')}      # ends of E/T found from inside, last column of the table of the intervals (rounded to five digits)
for (w,c),(a,b,x) in got.items():
    if a>Fr(ENDS[w][0])+Fr(1,10**5) or b<Fr(ENDS[w][1])-Fr(1,10**5): refuse('%s, %s chain: [%.6f, %.6f] does not contain the ends %s, %s that were found from inside: false number, wrong sign or wrong window'%(w,c,float(a),float(b),*ENDS[w]))
f=os.path.join(H,'..','numbers.tex'); s=open(f).read(); l=os.path.join(H,'certificates','LIST.txt'); L=open(l).read()
d5=lambda x,up: ('-' if x<0 else '')+'.%05d'%abs((math.ceil if up else math.floor)(x*10**5))
for key,k,i,prog in ((('S','first'),'fSfirst','iSfirst','two30s,joinS'),(('S','second'),'fSsecond','iSsecond','certconv(cert)'),(('T2','second'),'fTtwosecond','iTtwosecond','certT(cert)')):
    if key not in got: print('not found:',*key); continue
    a,b,x=got[key]; n=math.ceil(x*10**6); s=re.sub(r'^\\def\\%s\{[^}]*\}'%k,lambda _: '\\def\\%s{%d}'%(k,n),s,flags=re.M); s=re.sub(r'^\\def\\%s\{[^}]*\}'%i,lambda _: '\\def\\%s{$[%s,%s]$}'%(i,d5(a,False),d5(b,True)),s,flags=re.M)
    L=re.sub(r'^%s\s+%s .*\n'%key,'',L,flags=re.M).rstrip('\n')+'\n%s %s %.6f %.6f %s DATE certificates-of-the-first-chain\n'%(key[0],key[1],float(a),float(b),prog); print('entered: %s, %s chain: E/T in [%.6f, %.6f], f <= .%06d'%(key[0],key[1],float(a),float(b),n))
open(f,'w').write(s); open(l,'w').write(L)
v=[int(q) if q else None for q in (re.search(r'^\\def\\%s\{(\d*)\}'%k,s,re.M)[1] for k in ('fSfirst','fSsecond','fTtwosecond'))]   # also numbers entered earlier
if None in v: print('RESULT not complete: the paper keeps the implication only')
else:
    line=next((n for n,s_,t_ in (('A',43400,30000),('B',43800,30000),('C',44000,29500)) if max(v[:2])<=s_ and v[2]<=t_),None); print('RESULT','line %s of the theorem'%line if line else 'NO line of the theorem is reached','| largest f(S) .%06d, second f(T_2) .%06d'%(max(v[:2]),v[2]))
