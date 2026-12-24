# Two things: (1) region(): the list of rectangles in the plane of (mu,rho) that the certificate has to treat, used by cert_python.py;
# (2) main(): the floating point search for the test functions. The search is no part of the proof: the certificate accepts any test functions that pass.
# The stored files designs_ROW.json come from repeated runs of this search with different targets.
import json,time,resource
import os,sys;HERE=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,HERE)
def rss():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>4000: print('STOP memory',m);sys.exit(3)
    return m
from cert1 import *
from design import Des
ROWS=dict(half=dict(k=dict(a=1.4e4,sl=5e-20,n1=4000),nstar=.0025,mumax=0.,mu=(0.,0.),dm=0.),wide=dict(k=dict(a=1.4e4,sl=2e-20,n1=4500,Df=2000,K1=110),nstar=.01*.1875,mumax=4.75,mu=(-4.73,4.73),dm=.11),quarter=dict(k=dict(a=1.4e4,sl=9.6e-20,n1=3000,Df=2000,K1=100),nstar=.01*.1875,mumax=4.75,mu=(-4.73,-1.45),dm=.0911,mirror=True))
TR=json.load(open(os.path.join(HERE,'trial.json')));TR=TR+[(-m,k,1-n) for m,k,n in TR if m<0]
def Gf(row,mc):
    i=max(range(len(TR)),key=lambda j:TR[j][1]+mc*TR[j][2]);k,nu=TR[i][1],TR[i][2]
    return lambda m,r:(k+m*nu-m*r-row.errE)/6
def region(row,spec,dr=.0125):
    lo,hi=spec['mu'];n=1 if hi==lo else int(round((hi-lo)/spec['dm']));ms=np.linspace(lo,hi,n+1) if hi>lo else np.array([lo,lo]);R=[]
    iv=list(zip(ms[:-1],ms[1:]))
    if spec.get('mirror'): iv+=[(-b,-a) for a,b in iv]     # holes: mu -> -mu
    for m1,m2 in iv:
        G=Gf(row,(m1+m2)/2);r2=.5
        while r2>.004:
            d=min(dr,r2*.12);r1=r2-d;gm=min(G(m,r) for m in (m1,m2) for r in (r1,r2))
            if gm<=min(r2,1/12**.5)+1e-9: R.append(((m1,m2),(r1,r2)))
            r2=r1
    return R
def make(row,g,m,rr,G,start=None,z0=None,a0add=.3,rounds=6,hu=.0006,hw=.004,slack=.004,etamax=.92):
    mc=(m[0]+m[1])/2;rc=(rr[0]+rr[1])/2;Gc=G(mc,rc);b=None
    for e0,L0 in (start or (((.6,.17),(.88,.3)) if rc>.2 else ((max(.15,2.3*rc),.02+rc*.6),))):
        d=Des(g,rc,Gc,mc,m0=row.m0,n1=row.n1,kap=row.kap,tau=row.tau,etamax=etamax).design(min(e0,etamax-.01),L0)
        if b is None or d.s_id>b.s_id: b=d
    d=b;d.points();d.add=.01*np.ones(len(d.pq))
    c=Cell(row,d.al,np.zeros(len(BK)),d.eta,d.L,m,(z0 if z0 else rr[0],rr[1]),G);c.a0max+=a0add;c.M2=2*c.a0max+row.m0
    u=1-d.pq;du=hu*(u+1.5e-5);dw=hw*(d.pw+.003);P=np.array([np.maximum(u-du,0),np.minimum(u+du,1),np.maximum(d.pw-dw,0),d.pw+dw])
    for k in range(rounds):
        d.fit();c.be=d.be;v=dominate(c,pts=P);d.add=np.clip(d.add+(slack-v)*np.where(v<slack,.9,.5),-1.,1.2)
    d.fit();c.be=d.be
    return d,c
def main(name,tar,maxd=170,resume=False):
    spec=ROWS[name];row=Row(nstar=spec['nstar'],mumax=spec['mumax'],**spec['k']);g=Grid(28,True);cells_=region(row,spec);left=list(range(len(cells_)));out=[];bad=[];t0=time.time()
    if resume:
        old=json.load(open(os.path.join(HERE,'designs_%s.json'%name)));out=old['designs'];u=[tuple(map(tuple,x)) for x in old['uncovered']];left=[j for j,x in enumerate(cells_) if any(abs(x[0][0]-y[0][0])+abs(x[1][1]-y[1][1])+abs(x[1][0]-y[1][0])<1e-9 for y in u)]
    print(name,len(cells_),'rectangles H0 %.3g'%row.H0)
    def ev(d,idx):
        r=[]
        for i in idx:
            m,rr=cells_[i];c=Cell(row,d.al,d.be,d.eta,d.L,m,rr,Gf(row,(m[0]+m[1])/2));c.integrals(g);v=c.margin(d.KJ) if c.M0min>.02 else -9
            r.append(v if v>-9 and c.sG>0 and c.sZ<0 else -9)
        return np.array(r)
    while left and len(out)<maxd:
        # hardest region first: rectangle with the largest rho, mu nearest to 0
        i=max(left,key=lambda j:(round(cells_[j][1][1],4),-abs(sum(cells_[j][0]))));m,rr=cells_[i];G=Gf(row,(m[0]+m[1])/2);wid=max(.02,.16*rr[1])
        for fac,ro,sl,em in ((1.,6,.004,.92),(.5,8,.005,.92),(.16,10,.006,.92),(.16,10,.006,.62),(.16,10,.012,.92),(.16,10,.02,.58),(.16,8,.006,.75)):
            z0=max(rr[1]-max(wid*fac,rr[1]-rr[0]),.004);d,c=make(row,g,m,rr,G,z0=z0,rounds=ro,slack=sl,etamax=em);dominate(c);d.KJ=c.KJ;v=ev(d,[i])[0]
            tar=c.orderneed()[0]+c.L/c.eta2*3*row.E8*c.H0**2/(1-row.f)/(1-row.the)+3e-4
            if c.dom>0 and v>=tar: break
        wid=rr[1]-z0
        print('%d mu %.3f rho %.4f G %.4f fit %.4f dom %.4f KJ %.1f own %.4f'%(len(out),(m[0]+m[1])/2,rr[1],G(sum(m)/2,rr[1]),d.s_fit,c.dom,c.KJ,v),end=' ')
        if c.dom<=0 or v<tar: print('FAIL',[float('%.3g'%x) for x in c.domarg],flush=True);bad.append(i);left.remove(i);continue
        cand=[j for j in left if cells_[j][1][0]>=rr[1]-wid-1e-12 and max(-x*(1-2*r) for x in cells_[j][0] for r in cells_[j][1])<=c.a0max-12/12**.5]
        vs=ev(d,cand);cov=[j for j,x in zip(cand,vs) if x>=tar]
        out.append(dict(al=list(map(float,d.al)),be=list(map(float,d.be)),eta=d.eta,L=d.L,a0max=float(c.a0max),zmax=float(c.zmax),cells=[cells_[j] for j in cov],s=[float(x) for x in vs if x>=tar]))
        left=[j for j in left if j not in cov];print('covers',len(cov),'left',len(left),'%.0f s %.0f MB'%(time.time()-t0,rss()),flush=True)
    left=left+bad
    json.dump(dict(row=name,designs=out,uncovered=[cells_[j] for j in left]),open(os.path.join(HERE,'designs_%s.json'%name),'w'));print('designs',len(out),'uncovered',len(left))
if __name__=='__main__': main(sys.argv[1],float(sys.argv[2]),resume=len(sys.argv)>3)
