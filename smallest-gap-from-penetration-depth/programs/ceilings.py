# ceilings from points: (i) three readings, (ii) any non-negative mixture with free offset. argv: folder of points (twice the same)
import sys,numpy as np,resource
from scipy.optimize import nnls
sys.path.insert(0,__file__.rsplit('/',1)[0]); from bounds import Yn,inv,n as n_
XS=np.r_[0,np.geomspace(1e-3,60,3000)]; LY=np.log(np.concatenate([Yn(c)[0] for c in np.array_split(np.maximum(XS,1e-9),30)]))+XS
def Y(x):                                        # table of ln Y + x, beyond 60 the known series
    x=np.asarray(x,float); q=np.maximum(x,1); return np.where(x<60,np.exp(np.interp(x,XS,LY)-np.minimum(x,700)),np.sqrt(2*np.pi*q)*np.exp(-np.minimum(x,700))*(1+.375/q))
K={'sheet':lambda g,t:Y(g[None,:]/t[:,None]),'any':lambda g,t:np.minimum(1e9,.5/t[:,None]/np.cosh(np.minimum(300,g[None,:]/2/t[:,None]))**2)}
def grid(lo): return np.exp(np.arange(np.log(lo),np.log(6),.06))
def chi(t,s,e,g,kind,pen=None,mu=0):
    A=np.hstack([K[kind](g,t),np.ones((len(t),1)),-np.ones((len(t),1))])/e[:,None]; b=s/e; nr=np.sqrt((A*A).sum(0)); nr[nr<1e-250]=1; A=A/nr
    if mu: A=np.vstack([A,mu*np.r_[(g<pen)*1.,0,0]/nr]); b=np.r_[b,0]
    x,r=nnls(A,b,maxiter=20000); rr=A[:len(t)]@x-b[:len(t)]; return rr@rr,x/nr
def ceil(t,s,e,kind,d=9):
    best=chi(t,s,e,grid(1e-3),'sheet')[0]; lo,hi=1e-3,5.     # the same reference for both forms
    for _ in range(11):
        m=np.sqrt(lo*hi)
        if chi(t,s,e,grid(m),kind)[0]<best+d: lo=m
        else: hi=m
    return lo,best
def three(t,s,e,T1,k=2.):
    s0,e0,_=pick(t,s,e,t.min()); s1,e1,t1=pick(t,s,e,T1); s2,e2,t2=pick(t,s,e,2*T1)
    R=(s2-s0)/(s1-s0); dR=R*np.sqrt((e1/(s1-s0))**2+(e2/(s2-s0))**2+(e0*(1/(s1-s0)-1/(s2-s0)))**2)
    f=lambda D:float(Y(D/t2)/Y(D/t1)); return inv(f,R,1e-4,6),inv(f,R+k*dR,1e-4,6)
def pick(t,s,e,q):
    i=np.argsort(abs(t-q))[:3]; return s[i].mean(),np.sqrt((e[i]**2).sum())/3,t[i].mean()
def noise(t,s,floor):   # scatter about a local cubic
    r=s-np.polyval(np.polyfit(t,s,5),t); return max(floor,np.sqrt((r@r)/(len(t)-6)))
if __name__=='__main__':
    print('points | sigma | ceiling/Tc sheets, any positive weight | three readings T1=.05 .075 .1 (value<two sigma) | share from gaps below .5, 1, 1.76')
    L=[(sys.argv[1]+'/%s.txt'%n,n,1,1) for n in ('La','Pr','Nd','UTe2_A1_a','UTe2_A1_b','UTe2_A1_c','UTe2_B1_a','UTe2_B1_b','UTe2_B1_c')]+[(sys.argv[2]+'/%s.txt'%n,n,Tc,0) for n,Tc in (('NbSe2_1',7.2),('MgB2_a',38.3),('MgB2_c',38.3),('KFe2As2_1',0),('KFe2As2_2',0))]
    for f,n,Tc,own in L:
        d=np.loadtxt(f); t,s=d[:,0],d[:,1]
        if not own:
            if Tc==0: Tc=3.2
            t=t/Tc; s=1-(1+s)**-2 if 'NbSe2' not in n else 1-(1+s)**-2
        w=(t<.285)&(t>0); t,s=t[w],s[w]; sg=noise(t,s,3e-4 if own else 1e-3); e=np.full(len(t),sg)
        a,b=ceil(t,s,e,'sheet'),ceil(t,s,e,'any'); e2=np.maximum(e,.002 if n[-2:]!='_a' else .001); a2,b2=ceil(t,s,e2,'sheet'),ceil(t,s,e2,'any'); o=[]
        for T1 in (.05,.075,.1):
            try: o.append('%.2f<%.2f'%three(t,s,e,T1))
            except Exception: o.append('-')
        sh=[]
        if own and n in('La','Pr','Nd'):
            for g0 in (.5,1.,1.76):
                lo,hi=1e-2,1e5
                for _ in range(18):
                    mu=np.sqrt(lo*hi); c,x=chi(t,s,e,grid(1e-3),'sheet',g0,mu)
                    if c<a[1]+9: lo=mu; keep=x[:-2][grid(1e-3)<g0].sum()
                    else: hi=mu
                sh.append('%.4f'%keep)
        print('%-10s %2d %.3f-%.3f | %.4f | %.3f %.3f (chi2 %.0f) wide error %.3f %.3f | %s | %s'%(n,len(t),t.min(),t.max(),sg,a[0],b[0],a[1],a2[0],b2[0],' '.join(o),' '.join(sh)))
    rng=np.random.default_rng(3); t=np.linspace(.023,.283,27)
    for kind,g in (('sheet',.5),('any',.5),('sheet',.2)):
        c=[]
        for _ in range(15):
            G=g*np.r_[1,rng.uniform(1,6,3)]; p=rng.dirichlet(np.ones(4)); dr=1-.25*(t/.283)**2
            s=sum(pi*(Y(Gi*dr/t) if kind=='sheet' else 1-np.tanh(Gi*dr/2/t)) for pi,Gi in zip(p,G)); c.append(ceil(t,s+rng.normal(0,8e-4,27),np.full(27,8e-4),'sheet' if kind=='sheet' else 'any')[0])
        print('control: made-up curves, true edge %.2f (%s), gaps falling 25 per cent: ceilings below it %d of 15, lowest %.3f, median %.3f'%(g,kind,(np.array(c)<g).sum(),min(c),np.median(c)))
    print('UTe2 design, exact law 1-rho = 5 t^2, 30 points from T0 to .28; ceiling sheets / any')
    for T0 in (.04,.02,.01):
        t=np.linspace(T0,.28,30); print(' T0 %.2f:'%T0,'  '.join('noise %.4f: %.3f / %.3f'%(q,ceil(t,5*t*t,np.full(30,q),'sheet')[0],ceil(t,5*t*t,np.full(30,q),'any')[0]) for q in (2e-3,5e-4,2e-4)))
    print('a full gap .19 Tc forces at T/Tc =',' '.join('%.3f: n >= %.2f (any weight %.2f)'%(q,float(n_(.19/q)),.19/q*np.tanh(.19/q/2)-1) for q in (.02,.025,.03,.035,.04,.05,.06,.08)))
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
