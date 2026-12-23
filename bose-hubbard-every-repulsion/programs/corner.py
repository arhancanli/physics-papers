# Drives programs E and F for Proposition "certificate near one particle per site".
# usage: corner.py E | F1 | F2 | states | cover | controls | insulator        (WORK: folder for the bins and the accepted boxes; F1 and F2 must run before `cover` and `controls`)
import sys,os,subprocess,json,re,importlib.util
from fractions import Fraction as Fr
H=os.path.dirname(os.path.abspath(__file__)); W=os.environ['WORK']; os.makedirs(W,exist_ok=True); ok=True; MAR='.0005'
F1,F2=['A','B','C','D'],['E','E2','G','H','I','J','K','L','M']; ALL=F1+F2; INF=None
# region: rho1, rho2, U1, U2 (None: infinity).  Smaller U is covered by programs C and D: U <= 32 for [0.915,0.92], U <= 21 for [0.92,1].
TAB=[('0.915','0.9325','20',INF),('0.9325','0.935','20','28.75'),('0.9325','0.935','31.25',INF),('0.935','0.94','20','26.25'),('0.935','0.94','35',INF),('0.94','0.945','20','26'),('0.94','0.945','40',INF),('0.945','0.949','42',INF),
 ('0.949','0.955','48',INF),('0.955','0.96','72',INF),('0.96','0.965','100',INF),('0.965','0.97','129',INF),('0.97','0.975','3000',INF),('0.945','0.99','20.5','22')]
def want(n,c):
    global ok; print(('as expected  ' if c else 'NOT AS EXPECTED  ')+n,flush=True); ok&=bool(c)
def load(name):
    s=importlib.util.spec_from_file_location(name,os.path.join(H,name+'.py')); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
def exe():
    f=os.path.join(W,'cert_e')
    if not os.path.exists(f): subprocess.check_call([os.environ.get('CXX','c++'),'-O2','-std=c++17','-ffp-contract=off','-w','-DDM_=3','-o',f,os.path.join(H,'cert_e.cpp')])
    return f
def binsC():
    f=os.path.join(W,'c3.txt')
    if not os.path.exists(f): print('bins of program E:',subprocess.run([sys.executable,'-I','-B',os.path.join(H,'bins_c3.py'),'256',f],capture_output=True,text=True).stdout.strip()[:40],flush=True)
    return f
def table(add=1.0001e-5):
    """all trial states with the largest U; every energy raised by 10^-5, as in program F"""
    f=os.path.join(W,'corner_states%g.txt'%add); L=[l.split()+['1e300'] for l in open(os.path.join(H,'states3d.txt'))]+[l.split()[:4] for l in open(os.path.join(H,'dimer_states.txt'))]
    open(f,'w').write(''.join('%s %.13f %s %s\n'%(a,float(g)-add/6,k,u) for a,g,k,u in L)); return f
def runE(t,m=MAR,text=None,**e):
    s=text or open(os.path.join(H,'trees_corner',t+'.tree')).read(); return subprocess.run([exe(),'P',binsC(),table(),m],input=s,capture_output=True,text=True,env=dict(os.environ,**e)).stdout.strip().split('\n')[-1]
def runF(ts,m=MAR,**e):
    f=os.path.join(W,'b3.npy')
    if not os.path.exists(f): print(subprocess.run([sys.executable,'-I','-B',os.path.join(H,'bins_d.py'),'3','400',f],capture_output=True,text=True).stdout.strip()[:120],flush=True)
    return subprocess.run([sys.executable,'-B',os.path.join(H,'cert_f.py'),m]+ts,capture_output=True,text=True,env=dict(os.environ,WORK=W,**e)).stdout
def boxes(drop=None):
    r=[]
    for t in ALL:
        for b in json.load(open(os.path.join(W,'accepted_corner_%s.json'%t))):
            if b[5]: r.append((b[0],)+tuple(Fr(x) for x in b[1:5]))
    if drop is not None: del r[drop]
    # the ends of the boxes are doubles; an end within 10^-15 of a decimal number of the table is taken as this number
    D=sorted({Fr(x) for t in TAB for x in t[:2]}); return [(g,)+tuple(next((d for d in D if abs(d-x)<Fr(1,10**15)),x) for x in (a,b))+(u,v) for g,a,b,u,v in r]
def covered(bs,r1,r2,U1,U2):
    """exact: every elementary rectangle of (r1,r2) x (U1,U2) lies in one box; for boxes in 1/U the ends are inverted"""
    r1,r2,U1=Fr(r1),Fr(r2),Fr(U1); U2=None if U2 is None else Fr(U2)
    q=[(a,b)+((u,v) if g!=1 else (1/v,None if u==0 else 1/u)) for g,a,b,u,v in bs]; xs=sorted({r1,r2}|{x for b in q for x in b[:2] if r1<x<r2})
    for a,c in zip(xs,xs[1:]):
        col=[b for b in q if b[0]<=a and b[1]>=c]; us=sorted({U1}|({U2} if U2 is not None else set())|{y for b in col for y in b[2:] if y is not None and y>U1 and (U2 is None or y<U2)})
        for p,s in list(zip(us,us[1:]))+([(us[-1],None)] if U2 is None else []):
            if not any(b[2]<=p and (b[3] is None or (s is not None and b[3]>=s)) for b in col): return False
    return True
part=sys.argv[1]
if part=='E':
    n=0
    for t in ALL:
        o=runE(t); x=re.search(r'PROVED roots (\d+) leaves (\d+) outside (\d+) refused 0 constant n0>=([\d.e-]+)',o); ok&=x is not None; print('tree',t,'margin',MAR,':',o,flush=True); n+=int(x.group(1)) if x else 0
    print('root boxes',n); ok&=n==150
elif part in('F1','F2'):
    ts=F1 if part=='F1' else F2; o=runF(ts); print(o,end=''); ok&=len(re.findall(r'refused leaves 0 roots refused 0 ',o))==len(ts)
elif part=='cover':
    b=boxes()
    for r1,r2,u1,u2 in TAB: x=covered(b,r1,r2,u1,u2); ok&=x; print('density [%s,%s]  U from %s to %s  covered: %s'%(r1,r2,u1,u2 or 'infinity',x))
elif part=='states':
    T=load('trial_states'); AR=T.AR; U={}; ns=len(open(os.path.join(H,'states3d.txt')).readlines()); S=[[Fr(float(x)) for x in l.split()] for l in open(os.path.join(H,'states3d.txt'))]; par={}; fam={}; num={}; worst=None; bad=0; dim=set()
    for t in ALL:
        for l in open(os.path.join(H,'trees_corner',t+'.tree')):
            w=l.split()
            if w[0]=='R': u=(Fr(0),Fr(0)) if w[1]=='1' else (Fr(float(w[4])),Fr(float(w[5]))); inf=w[1]=='1'; ids=w[6:8]
            elif w[0]=='L': ids=w[6:10]
            else: continue
            for i in map(int,ids):
                if i>=ns: dim.add(i); continue
                a=U.setdefault(i,[u[0],u[1],False]); a[0]=min(a[0],u[0]); a[1]=max(a[1],u[1]); a[2]|=inf
    for f in ('trial_states.txt','trial_states_corner.txt'):
        for l in open(os.path.join(H,f)):
            w=l.split()
            if w[0]=='3': par[int(w[1])]=(w[2],[float(x) for x in w[3:]])
    for i,(u1,u2,inf) in sorted(U.items()):
        r,g,k=S[i]; t,p=par[i]; num[t]=num.get(t,0)+1; good=True
        if inf: good=k==0 and t in 'VHh'                                  # boxes that contain U = infinity use only states with at most one particle per site
        if t=='V': good&=r==g==k==0; ex=[AR(Fr(0))]
        elif t=='O': ex=[AR(-6*(r-g)+u*(r*r/2-k)) for u in (u1,u2)]
        elif t=='D': good&=r==1 and 0<k and 57*k<3; ex=[-4*AR(k)/AR(k/(3-57*k)).sqrt()+AR(6*g)]
        else:
            if t not in fam: fam[t]=T.KIND[t]()
            C=fam[t]; rr,q,e=C.exact(C.vector(*p[:2],p[2:])); good&=not inf or q==0
            if rr>=r: w=r/rr;r0=q0=Fr(0);e0=0
            elif t=='H': w=(1-r)/(1-rr);r0,q0,e0=Fr(1),Fr(0),0
            else: w=(2-r)/(2-rr);r0,q0,e0=Fr(2),Fr(2),-12
            good&=0<w<=1 and w*rr+(1-w)*r0==r; ex=[AR(w)*(e+AR(u*q))+AR(1-w)*(e0+AR(u*q0))-AR(-6*g+u*k) for u in (u1,u2)]
        good=bool(good) and all(bool(x<AR(T.TOL)) for x in ex); bad+=not good; m=max(float(x.upper()) for x in ex); worst=m if worst is None else max(worst,m)
        if not good: print('REFUSED',i,t,ex)
    ok&=bad==0; print('%d states of cells or products used by the boxes'%len(U),dict(sorted(num.items())),'refused %d'%bad,'energy above the table by at most %.2e (allowed 5e-06), for all U that occur; %d states with holes and pairs used'%(worst,len(dim)))
elif part=='controls':
    b=boxes(); want('density [0.9325,0.935], every U from 20, is not covered',not covered(b,'0.9325','0.935','20',None)); want('density [0.945,0.99], U up to 23, is not covered',not covered(b,'0.945','0.99','20.5','23'))
    want('one root box removed: a row is not covered (3 trials)',all(not all(covered(boxes(i),*t) for t in TAB) for i in (0,20,35)))
    o=[runE(t,'.002') for t in ('E2','L')]; want('margin raised from 0.0005 to 0.002: program E refuses trees E2 and L: '+' | '.join(re.sub('.*?(refused \\d+).*','\\1',x) for x in o),all('refused 0' not in x for x in o))
    keep=open(os.path.join(W,'accepted_corner_E2.json')).read(); k=int(re.search(r'roots refused (\d+)',runF(['E2'],'.002')).group(1)); open(os.path.join(W,'accepted_corner_E2.json'),'w').write(keep); want('the same for program F, tree E2: refused %d'%k,k>0)
    o=runE('J',NO_SECOND_GRAM='1'); want('without the second Gram matrix: program E refuses tree J: '+re.sub('.*?(refused \\d+).*','\\1',o),'refused 0' not in o)
    # witnesses of tree B moved into the open window
    os.makedirs(os.path.join(W,'moved'),exist_ok=True); L=open(os.path.join(H,'trees_corner','A.tree')).read().split('\n'); out=[]; on=False
    for l in L:
        w=l.split()
        if w and w[0]=='R': on=w[1]=='0' and float(w[3])>.9325 and 20<float(w[5])<=32.5 and float(w[4])>=28; l=' '.join(w[:4]+['29.5','30.5']+w[6:]) if on else l
        if on and l: out.append(l)
    txt='\n'.join(out)+'\n'; open(os.path.join(W,'moved','X.tree'),'w').write(txt); n=sum(l[0]=='R' for l in out); o=runE('X',text=txt); f=runF(['X'],TREES=os.path.join(W,'moved')); k=int(re.search(r'roots refused (\d+)',f).group(1)); e=int(re.search(r'refused (\d+)',o).group(1))
    want('%d boxes of tree A moved to U in [29.5,30.5] at density above 0.9325: refused by E %d, by F %d'%(n,e,k),n>0 and e>0 and k>0)
elif part=='insulator':
    f=table(1e-7); v=[]
    for r,us in (('0.9998',['21','23','25']),('0.998',['35','50','100','200']),('0.95',['35'])):
        o=subprocess.run([exe(),'W',binsC(),f,'0']+[z for u in us for z in (r,u)],capture_output=True,text=True).stdout; print(o,end='',flush=True); v+=[(r,float(re.search(r'U (\S+)',l).group(1)),float(re.search(r'worst/rho (\S+)',l).group(1))) for l in o.strip().split('\n')]
    want('close to one particle per site: positive at U=21, negative at U=23 and above',len(v)==8 and all((x>0)==(u==21) for r,u,x in v))
else: ok=False
print('RESULT corner',part,'OK' if ok else 'FAIL')
