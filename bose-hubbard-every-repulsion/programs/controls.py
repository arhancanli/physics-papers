# Controls that must fail.  Parts 1-4 run the two certifying programs on wrong or incomplete input; parts 5-6 evaluate the final inequality in floating point where the statement is false.
import sys,os,subprocess,tempfile,re
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); ok=True
rng=np.random.default_rng(5)
def modes(d,L):
    k=np.arange(L//2+1); m=np.where((k==0)|(2*k==L),1,2).astype(float); x=2*np.pi*k/L; o=(1-np.cos(x))/d; s=np.sin(x)**2; s[s<1e-20]=0
    O,S,Wt=o,s,m
    for _ in range(d-1): O=np.add.outer(O,o).ravel(); S=np.add.outer(S,s).ravel(); Wt=np.multiply.outer(Wt,m).ravel()
    q=np.ones(len(O),bool); q[0]=False; return O[q],S[q],Wt[q]/L**d
def J(md,e0,la,nu,M0,Mw,zs,TT=0.,d=3):
    O,S,W=md; m=(O<e0)&(S>0); e=e0-O[m]; M=2*d*(M0+Mw*O[m]); a=la*S[m]/M; out=[]
    for z in zs:
        g=np.full(e.shape,np.inf)
        for t in np.logspace(-4,3,57) if nu is None else np.logspace(-4,-.0005,40):
            b=t*e if nu is None else t*nu; k=2*np.sqrt(b*a); l=e+b if nu is None else 2*nu-2*np.sqrt((nu-e)*(nu-b)); g=np.minimum(g,b*z+np.maximum(l-k*z,0)**2/(4*k))
        if TT: g=g+e*e*TT/(4*la*S[m])
        out.append((g*W[m]).sum())
    return max(out)
def search(f,x0,n=260):
    best=f(x0); x=np.array(x0,float); s=.5
    for i in range(n):
        y=x+s*rng.normal(size=len(x)); v=f(y)
        if v>best: best,x=v,y; s=min(s*1.3,.8)
        else: s*=.97
    return best,x
def hard(d,L,rho,y,TT=0.,n=220):   # U=infinity: a = |0><1|, z=1-2 rho
    md=modes(d,L); G=rho*(1-rho)+y*rho**2; z=1-2*rho
    def f(p):
        e0=min(1.,np.exp(p[0])); la=np.exp(p[1]); v=1/(1+np.exp(-p[2])); b=1-(2-v)*rho+rho*y/v; mm=min(4*G*G,4*rho*rho)
        return (G*(1-d*la/4)-(1-e0)*rho-J(md,e0,la,None,b*z+2*G-z*z+mm,z*z-mm,[z],TT,d))/rho/e0
    return search(f,[-.2,-1.5,1.],n)
def gutz(r,U):   # max of <a>^2-U k2/6 at density r, states with p3=0
    p2=np.linspace(0,r/2,4001); p1=r-2*p2; p0=1-p1-p2; ok=(p0>=0)&(p1>=0); p0=np.maximum(p0,0);p1=np.maximum(p1,0); v=np.where(ok,p1*(np.sqrt(p0)+np.sqrt(2*p2))**2-U*p2/6,-9); return v.max()

def want(name,cond):
    global ok; print(('as expected  ' if cond else 'NOT AS EXPECTED  ')+name,flush=True); ok&=bool(cond)
def run(prog,*a):
    p=subprocess.run([sys.executable,'-I','-B',os.path.join(HERE,prog)]+list(a),capture_output=True,text=True); return p.stdout
TINY={'W':'W 0.4999 0.5 0.25 0.2501 0.784941838 0.242064201 0.785237085 0.488379615\n','F':'F 0.4999 0.5 0.265625 0.265725 0.723147513 0.259730506 0 0.0117757676\n'}
d=tempfile.mkdtemp(); fn={}
for t in TINY: fn[t]=os.path.join(d,t); open(fn[t],'w').write(TINY[t])
fa=os.path.join(d,'both'); open(fa,'w').write(TINY['W']+TINY['F'])
A=lambda *a:run('cert_a.py','boxes','--depth','0',*a); B=lambda *a:run('cert_b.py',*a); ref=lambda s:int(re.search(r'refused (\d+)',s).group(1))
o=[ref(f(  '--file',fa,'--smin',s)) for s in ('0.0105','0.02') for f in (A,B)]
want('1. constant raised: two very small boxes at rho=1/2; refused with 0.0105: A %d, B %d; with 0.02: scheme W is refused by both programs: A %d, B %d boxes'%tuple(o),o[0]==o[1]==0 and o[2]>=1 and o[3]>=1)
o=[ref(f('--file',fn['W'],'--switch','18')) for f in (A,B)]; want('2. scheme W started at U=18 in the small box: refused by A %d, by B %d'%tuple(o),o==[1,1])
o=[run('cert_a.py','energy','--switch','24'),B('--file',fn['F'],'--switch','24')]; want('3. scheme F up to U=24: the product state does not reach y_* : '+' | '.join(re.search(r'product state.*',x).group(0) for x in o),all(re.search(r'product state.*FAIL',x) for x in o))
o=[run('cert_a.py','cover','--drop',str(i)) for i in (3,200,450)]+[B('--drop','20')]; want('4. one box removed: the boxes do not cover the region (3 trials with A, 1 with B)',all('False' in x and 'FAIL' in x for x in o))
v=[hard(1,L,.5,(1/np.pi-.25)/.25)[0] for L in (10,100,1000,10000,100000)]
want('5. one dimension, hard cores, rho=1/2, exact G=1/pi: best value of the final inequality for L=10,...,10^5: '+' '.join('%.2f'%x for x in v),all(a>b+.2 for a,b in zip(v,v[1:])) and v[-1]<-1.5)
md=modes(3,40); res={}
for U in (4,9,15,20,29.4,40,80):
    rp=np.linspace(0,.995,60); eg=np.array([gutz(r,U) for r in rp]); g1=max(gutz(1.,U),0); vals=[]
    for G in sorted({max(g1,4/U*.9),max(g1,4/U*.9)*.5+.5,.7,.8,.9,1.}):
        if G<g1: continue
        b=np.min((G-eg)/(1-rp)); f=lambda p:(lambda e0,la:G*(1-3*la/4)-(1-e0)-J(md,e0,la,None,b-1+U/3,1.,[1.]))(min(1.,np.exp(p[0])),np.exp(p[1]))
        vals.append(search(f,[-.2,-1.5],90)[0])
    res[U]=min(vals)
want('6. one particle per site, scheme F: smallest value over the admissible G: '+', '.join('U=%g: %.2f'%x for x in res.items()),res[4]>0 and res[9]>0 and all(res[U]<0 for U in res if U>=15))
z=-1+3*.5*12/80; want('   one particle per site, scheme W: needs z >= 0, but z <= -1 + 3 k_2 <= -1+18/U < 0 for U > 18',z<0)
print('RESULT controls '+('OK' if ok else 'FAIL'))
