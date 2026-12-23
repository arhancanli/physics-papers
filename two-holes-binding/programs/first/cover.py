# FIRST PROGRAM, all values of J. Combines the lower bounds for one hole (grid.txt) with the sums N,T,B,A of the trial states (output of
# first/pair.cpp) and decides the four parts of the theorem in exact rational arithmetic (Section 5 of the paper).
#   eps(J) = E(1)-E(0)-J(1+g) does not depend on g, is concave and non-decreasing; u(J,g) = (-T + J B/2 - J(1+g)A/4)/N is linear in J.
# The program first checks that every grid point occurs exactly once for every trial family; a missing line is an error.
# usage: cover.py FILE [drop TYPE G J] [lower X]      drop, lower: controls (delete one line; lower all one-hole bounds by X); both must fail
import os,re,sys
from fractions import Fraction as Fr
root=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
low={Fr(int(a),1000):Fr(int(b),10000)-2*Fr(int(a),1000) for a,b in (z.split(':') for z in open(os.path.join(root,'grid.txt')).read().split())}   # J -> lower bound of eps(J)
grid=sorted(low); data={}; arg=sys.argv[2:]
for l in open(sys.argv[1]):
    if not l.startswith('PAIR'): continue
    m=re.fullmatch(r'PAIR ([dp]) g (-?\d+) J (\S+) hops (\d+) states \d+ extent (\d+) energy \S+ bad (\d+) X (-?\d+) Y (-?\d+) N (\d+) T (-?\d+) B (\d+) A (\d+)',l.strip()); assert m,l
    ty,g,J=m[1],int(m[2]),Fr(m[3]); assert m[6]=='0' and int(m[5])<=18 and int(m[9])>0 and int(m[7])!=0 and int(m[8])==(-int(m[7]) if ty=='d' else 0),l
    assert (ty,g,J) not in data,('twice',l); data[ty,g,J]=tuple(int(m[i]) for i in (9,10,11,12))
if arg and arg[0]=='drop' and len(arg)==4: del data[arg[1],int(arg[2]),Fr(arg[3])]
elif arg and arg[0]=='lower' and len(arg)==2: low={k:v-Fr(arg[1]) for k,v in low.items()}
elif arg: sys.exit('unknown arguments')
def u(J,g,s): N,T,B,A=s; return (-T+J*Fr(B,2)-J*(1+g)*Fr(A,4))/N
def fl(x): n=int(x*10**4//1); return '%s%d.%04d'%('-' if n<0 else '',abs(n)//10**4,abs(n)%10**4)     # rounded down
ok=True
for name,ty,g,a,b in (('two holes bind (p-wave state), g= 1, 0.3<=J<=0.35','p',1,'0.3','0.35'),('d-wave state, g= 1, J>=0.35','d',1,'0.35',None),
                      ('d-wave state, g= 0, J>=0.4','d',0,'0.4',None),('d-wave state, g>=-1, 0.4<=J<=13','d',-1,'0.4','13')):
    need=[x for x in grid if Fr(a)<=x and (b is None or x<=Fr(b))]
    assert need[0]==Fr(a) and (b is None or need[-1]==Fr(b)),'grid does not reach the ends'
    use=need if b is None else need[:-1]
    miss=[float(x) for x in need if (ty,g,x) not in data and not (ty=='p' and x==need[-1])]
    if miss: print(name,': MISSING GRID POINTS',miss); ok=False; continue
    r=[]
    for x in use:
        s=data[ty,g,x]; m=[2*low[x]-u(x,g,s)]
        if x!=grid[-1]: y=grid[grid.index(x)+1]; m.append(2*low[y]-u(y,g,s))          # both ends of [x,y]
        else:                                                                          # J >= last grid point: slope of u must be <= 0
            sl=(Fr(s[2],2)-(1+g)*Fr(s[3],4))/s[0]; ok&=sl<=0; print('   slope of the pair energy for J>=%s: %.4f'%(x,float(sl)))
        ok&=min(m)>0; r+=m
    print(name,': smallest margin %.5f'%float(min(r)),'on',len(use),'intervals, ends included')
for ty,g in (('p',1),('d',1),('d',0),('d',-1)):
    print('TABLE %s g=%2d '%(ty,g),'  '.join('J=%g: %s'%(float(x),fl(2*low[x]-u(x,g,data[ty,g,x]))) for x in grid if (ty,g,x) in data and x<=3))
for x in ('1/2','1'):   # largest extra repulsion V for which the state of g=1 stays below two holes
    x=Fr(x); print('J=%s: a d-wave state stays below two single holes up to V/J = %s'%(x,fl(max((2*low[x]-u(x,1,s))*s[0]/s[3]/x for s in (data['d',g,x] for g in (1,0,-1))))))
print('RESULT',ok); sys.exit(0 if ok else 2)
