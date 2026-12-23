# zero_temperature_1.py: the numbers at T=0 of Sections 2 and 12 and the two factors of Theorem 2.8. Ball arithmetic (Arb) for the formulas, rigorous bounds N-<=N<=N+ of the distribution function of E.
# rigorous lower/upper bounds N-(l) <= N(l) <= N+(l), N(l)=|{q in [-pi,pi]^d: E(q)<=l}|/(2pi)^d, E=sum(2-2cos q_i)
import numpy as np, math
MARG=1e-10     # relative and absolute allowance for float64 rounding (sums of <=2e4 nonnegative terms: error < 1e-11)
class CDF:
    def __init__(s,d,M=6000):
        s.d=d; s.M=M; s.dl=4/M; i=np.arange(M+1); c=np.arccos(np.clip(1-i*s.dl/2,-1,1))/np.pi; p=np.diff(c); q=p.copy()
        for _ in range(d-1): q=np.convolve(q,p)
        s.cum=np.concatenate([[0.],np.cumsum(q)])      # cum[n]=P(index sum<=n-1)
        s.vol={2:1/(4*math.pi),3:1/(6*math.pi**2)}[d]   # ball volume/(2pi)^d = vol*r^d
    def up(s,l):
        l=np.asarray(l,float); n=np.clip(np.floor(l/s.dl+1e-9).astype(int)+1,0,len(s.cum)-1); a=np.minimum(s.cum[n]*(1+MARG)+MARG,1.)
        r2=np.where(l<2,6*(1-np.sqrt(np.maximum(1-np.minimum(l,2)/3,0))),1e9); b=s.vol*r2**(s.d/2)*(1+MARG); return np.where(l>=4*s.d,1.,np.minimum(a,b))
    def lo(s,l):
        l=np.asarray(l,float); n=np.clip(np.floor(l/s.dl-1e-9).astype(int)+1-s.d,0,len(s.cum)-1); a=np.maximum(s.cum[n]*(1-MARG)-MARG,0.)
        b=np.where(l<=9.8,s.vol*np.minimum(l,9.8)**(s.d/2)*(1-MARG),0.); return np.where(l>=4*s.d,1.,np.maximum(a,b))

from flint import arb, ctx; ctx.prec=100
up=lambda x: float(x.upper())*(1+1e-15 if x>0 else 1-1e-15); lo=lambda x: float(x.lower())*(1-1e-15 if x>0 else 1+1e-15); pi=arb.pi()
N3,N2=CDF(3),CDF(2)
def summ(N,l,c):      # upper bound of sum_i c_i [N(l_{i+1})-N(l_i)], c_i>=0
    c=np.asarray(c,float); P,M=N.up(l),N.lo(l); k=np.concatenate([[-c[0]],c[:-1]-c[1:],[c[-1]]]); t=np.where(k>=0,k*P,k*M); return float(t.sum()+1e-11*np.abs(t).sum())
def mesh(n,l0,top,extra=()):
    return np.unique(np.concatenate([l0*(top/l0)**(np.arange(n+1)/n),[top],[x for x in extra if x<top]]))
def T0val(d,b,c1c2,hopf,emax,cells=40,n=4000):   # T=0: 1/2-b d(1-h(e))-int (1-bE)^+ sqrt(d(c1+c2 C)/(2E)); integrand decreasing in E
    N={2:N2,3:N3}[d]; top=min(4.*d,1/b); l0=1e-7; l=mesh(n,l0,top); g=np.linspace(.5,emax,cells+1); worst=9
    for i in range(cells):
        ea,eb=arb(g[i]),arb(g[i+1]); a1,a2=c1c2(ea); b1,b2=c1c2(eb); c1,c2=max(up(a1),up(b1)),max(up(a2),up(b2)); assert c2>=0 and b*d*2*(c1+c2)>=c2
        c=[up((1-arb(b)*arb(x))*(d*(arb(c1)+arb(c2)*(1-arb(x)/(2*d)))/(2*arb(x))).sqrt()) if b*x<1 else 0. for x in l[:-1]]
        head=arb('1.0001')*((arb(d)*(arb(c1)+arb(c2))/2).sqrt())*(arb('1.5')*arb(l0)/(6*pi*pi) if d==3 else 2*arb(l0).sqrt()/(4*pi)); worst=min(worst,lo(arb('0.5')-arb(b)*d*(1-min(hopf(ea),hopf(eb),key=lambda r:lo(r)))-arb(summ(N,l,c))-head))
    return worst
if __name__=='__main__':
    if 1:
        for d,b0,lams in ((3,.12,(.1,.4,.8,1.2,1.4)),(2,.18,(.02,.1,.19))):
            for lam in lams:
                f=lambda e,lam=arb(str(lam)):(e+lam/(2*d),e+lam/d); h=lambda e,lam=arb(str(lam)):e-lam/(2*d); print('staggered d=%d lam=%g : m >= %.5f'%((d,lam)+(max(T0val(d,b,f,h,up((arb(d)*(d+1)).sqrt()/(2*d))) for b in (b0,b0+.02,b0+.05,b0+.08)),)),flush=True)
        for d,b0,dels in ((3,.12,(.1,.5,.8,1.,1.5,1.9)),(2,.18,(.1,.3,.45))):
            for de in dels:
                D=arb(str(de)); f=lambda e,D=D:(e*(4+2*D)/(4+D),e*(4+2*D+D*D/2)/(4+D)); h=lambda e,D=D:4*e/(4+D); print('easy plane S=1/2 d=%d del=%g : m >= %.5f'%(d,de,max(T0val(d,b,f,h,(d+1)/(2*d)) for b in (b0,b0+.03))),flush=True)
        print('m_3 >= %.5f'%T0val(3,.12,lambda e:(e,2*(arb(2)/3-e)),lambda e:e,up(arb(12).sqrt()/6)))
        for d,N in ((2,N2),(3,N3)):
            l=mesh(4000,1e-7,2.*d)
            for de in ('0','0.5','1','1.5','1.9','2'):
                D=arb(de); c=lambda x:(1+D/2)+(1+D/2+D*D/8)*(1-x/(2*d)); J=arb(summ(N,l,[up((1-arb(x)/(2*d))*(d*c(arb(x))/(2*arb(x))).sqrt()) for x in l[:-1]]))+arb('1.0001')*(d*c(arb(0))/2).sqrt()*(arb('1.5')*arb(1e-7)/(6*pi*pi) if d==3 else 2*arb(1e-7).sqrt()/(4*pi)); h=8/(4+D); assert h.sqrt()>J; print('easy plane S=1 d=%d del=%s : m >= %.4f'%(d,de,lo(h/2-h.sqrt()*J)),flush=True)
        x=arb('3.9'); q=pi**2/3-4*x*(1-x).exp()-(pi**2/2-4)*9*x*(1-9*x).exp(); print('winding, x=3.9: factor >=',lo(q/x))
        r=(1+arb('0.5')+(arb(1)).exp()/2*pi.sqrt()/2*(1-arb(1).erf()))/pi; print('winding, largest weight: factor <=',up(r))
    print('RESULT zero_temperature_1 done')
