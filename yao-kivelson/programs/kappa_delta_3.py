"""Third, separately written evaluation of delta(kappa), eq. (B.9) of the paper: the time integrals are done in closed form with erfcx, no cells in t.
For one beta, one xi and any cut t1 (with a=2D+6, G(t;m)=2 N t exp(beta m - beta a + N' t)):
  e_F <= (2/pi) [ 2N e^{beta(n+1)-beta a} I0(t1) + E1(xi^2 t1^2/4) ],  I0 = int_0^t1 exp(-xi^2 t^2/4 + N' t) dt,
  e_q <= (xi/sqrt pi) 2N e^{-beta a} t1 I0(t1) + 2 erfc(xi t1/2).
Walk counts, density of states and the bound on |Delta(k)| are recomputed here; the sums use the constants given as arguments: C0 (density of states) and G1 (|Delta|>=G1 kappa).
Usage: kappa_delta_3.py C0 G1 [short | hi0]   (hi0: only the intervals below hi0, to continue an interrupted run)"""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, collections, sys, functools
print=functools.partial(print,flush=True)
from scipy.special import erfcx, erfc, exp1
from scipy.integrate import quad
C0,G1=(float(sys.argv[1]),float(sys.argv[2])) if len(sys.argv)>2 else (.0499,9.)
def ingredients(n=1500):
    d=2*np.pi/n; k=(np.arange(n)+.5)*d; E=np.linspace(.1,1,46); cnt=np.zeros(46); m=9e9
    for a in range(0,n,50):
        K=k[a:a+50,None]; f=2*np.abs(1+np.exp(-1j*K)+np.exp(-1j*k)); D=4*np.abs(np.sin(K)-np.sin(k)-np.sin(K-k)); cnt+=[(f<=e).sum() for e in E]
        if (f<=1).any(): m=min(m,D[f<=1].min())
    return (cnt/n**2/E**2).max(),m
def walks(DM):
    # up site (i,j,0) has down neighbours (i,j),(i-1,j),(i,j-1); hexagon at 0: up cells 0,-a1,-a2 and down cells -a1,-a2,-a1-a2
    nb=lambda s:[(s[0],s[1],1-s[2]),(s[0]+2*s[2]-1,s[1],1-s[2]),(s[0],s[1]+2*s[2]-1,1-s[2])]
    hexa=[(0,0,0),(-1,0,0),(0,-1,0),(-1,0,1),(0,-1,1),(-1,-1,1)]; assert all(sum(t in hexa for t in nb(s))==2 for s in hexa)
    dist=dict.fromkeys(hexa,0); q=collections.deque(hexa)
    while q:
        s=q.popleft()
        if dist[s]<DM+4:
            for t in nb(s):
                if t not in dist: dist[t]=dist[s]+1; q.append(t)
    N=np.bincount([d for d in dist.values() if d<=DM]); W=np.zeros(DM+1,int)
    for s,d in dist.items():
        if d>DM+3: continue
        for a in nb(s):
            for b in nb(a):
                if b!=s:
                    for c in nb(b):
                        if c!=a:
                            m=min(d,dist.get(c,10**9))
                            if m<=DM: W[m]+=1
    return N,W
BET=np.array([.01,.015,.02,.03,.045,.06,.08,.1,.13,.17,.2,.25,.3,.35,.4,.5,.6,.7,.8,.9,1.,1.15,1.3,1.5,1.8,2.2,2.6])
class Dh:
    def __init__(s,lo,hi,n):                                # norms at hi, gap at lo: valid for all kappa in [lo,hi]
        b=BET[2*hi*np.exp(BET)<.7]; s.b=b[:,None]; y=2*hi*np.exp(b); z=2*hi*np.exp(-b); s.n=n
        s.N=(6*np.exp(b)/(1-y))[:,None]; s.M=(3*np.exp(b)/(1-y)-3*np.exp(-b)/(1-z))[:,None]      # N'_beta summed as two geometric series
        eta=24*hi*hi/(1-2*hi); s.g=G1*lo; s.red=1-eta/(G1*hi)
    def I0(s,xi,t,L=0.): u=s.M/xi; return np.sqrt(np.pi)/xi*(erfcx(u-xi*t/2)*np.exp(L+s.M*t-(xi*t)**2/4)-erfcx(u)*np.exp(L))      # e^L I0(t)
    def __call__(s,D):
        if s.n+1>D+2: return 2.
        a=2*D+6; xi=np.concatenate([np.geomspace(.8,120,60)/a,s.g*np.geomspace(.05,1.5,30)])[None]
        def cut(L):                                        # t with 2N t e^{L+N't}=2, bisection in t (any t1 is allowed)
            u,v=np.zeros_like(s.M),np.maximum(-L,1.)/s.M*2+1/s.M
            for _ in range(80): w=(u+v)/2; big=np.log(s.N*np.maximum(w,1e-300))+L+s.M*w>0; v=np.where(big,w,v); u=np.where(big,u,w)
            return u
        with np.errstate(all='ignore'):
            L=s.b*(s.n+1)-s.b*a; t=cut(L); eF=2/np.pi*(2*s.N*s.I0(xi,t,L)+exp1((xi*t)**2/4))
            L=-s.b*a; t=cut(L); eq=xi/np.sqrt(np.pi)*2*s.N*t*s.I0(xi,t,L)+2*erfc(xi*t/2)
            X=(xi/s.red)**2; Q=C0*X*np.exp(-s.g**2/X)+np.exp(-1/X)
            ok=lambda z:np.where(np.isfinite(z)&(z>=0),z,9.).min(0); r=ok(eF)+2*Q[0]+ok(eq); r=r[np.isfinite(r)]; return min(2.,float(r.min())*(1+1e-6)) if len(r) else 2.
def sites(a,b): h=lambda n:6*(n+(n//2)*((n-1)//2)); return h(b)-h(a)        # sum of 6([D/2]+1), a<=D<b
def delta(lo,hi,W,show=False):
    DM=len(W)-1; tot=0.
    for n in range(2,8):
        F=Dh(lo,hi,n); D=0; S=0. if n==2 else 2.*sites(0,n+1)
        while True:
            b=D+1 if D<60 or (n==2 and D<=DM) else int(D*((1.008 if D<2000 else 1.02) if n==2 else 1.05))+1; v=F(D)
            if n>2: S+=v*sites(D+n+1,b+n+1)
            elif b<=DM+1: S+=v*W[D:b].sum()                  # exact counts for D<=DM; DM is the end of a block
            else:                                            # Abel summation with sum_{D'<=X} W <= 12 sum_{D'<=X+3} N and v decreasing
                if D==DM+1: S+=v*(12*sites(0,DM+4)-W.sum())
                S+=v*12*sites(D+3,b+3)
            D=b
            if v<1e-25 and D>50/lo: break
        tot+=2*hi**n/4*S*(1 if n==2 else 3*2**n)
        if n==2: two=tot
    R=int(4*D); tot+=sum(6*(2*hi)**n/4*2*sites(0,R+n) for n in range(8,90))
    if show: print('   n=2 part %.6f, n>=3 part %.2e'%(two,tot-two))
    return tot
if __name__=='__main__':
    st=float(sys.argv[3]) if len(sys.argv)>3 and sys.argv[3]!='short' else 1e-3
    r,m=ingredients(); print('density of states constant %.5f (paper 0.0499), min |Delta|/kappa where 2|f|<=1: %.3f (paper 9), grid values'%(r,m)); assert r<.0499 and m>9
    N,W=walks(120); print('N(D)=6([D/2]+1), D<=120:',all(N[d]==6*(d//2+1) for d in range(121)),'; 3-step walks',W[:4],'; at most 12 N(D) + 4 boundary rows beyond: max W/N for D>=60 = %.3f'%(W[60:]/N[60:]).max())
    F=Dh(1e-3,1e-3,2); D=40; xi=.05; b=np.argmin(abs(BET-.5)); t=3.; g=lambda u:np.exp(-(xi*u)**2/4+F.M[b,0]*u)
    print('closed form of I0 against quadrature: %.1e relative'%abs(F.I0(np.array([[xi]]),t)[b,0]/quad(g,0,t)[0]-1))
    # control: with the trivial bound Dhat=2 up to D=50/kappa the comparison fails (> 0.018)
    print('CONTROL trivial bound 2 up to 1/kappa: %.2f, larger than 0.01812, useless as it must be'%(2*1e-6/4*2*12*sites(0,1000)))
    print('RESULT delta(0.001) <= %.6f'%delta(1e-3,1e-3,W,True),flush=True); print('RESULT delta(0.0005) <= %.6f'%delta(5e-4,5e-4,W),flush=True)
    if sys.argv[-1]=='short': sys.exit()
    hi=st; w=0; c=0
    while hi>1e-9:
        lo=hi/(2**(1/12) if hi>4e-4 else 2); d=delta(lo,hi,W); c+=1
        print('   [%.4g,%.4g]: %.3e'%(lo,hi,d),flush=True)
        w=max(w,d); hi=lo
    print('RESULT sup over [%.1e,%.4g], %d intervals: delta <= %.6f ; cost (2/9)(0.08165-0.0001083)-1e-11-delta >= %.5f'%(hi,st,c,w,2/9*(.08165-.0001083)-1e-11-w))
    rho=np.geomspace(2000,1e14,5000); Nb=6*np.exp(.5)/(1-2e-9*np.exp(.5)); M=3*(np.exp(.5)-np.exp(-.5))*(1+1e-8); t1=rho/(4*M); x2=8*np.log(rho)/t1**2; G=2*Nb*np.exp(-rho/4)
    v=2/np.pi*(G*np.exp(1.5)*t1+exp1(2*np.log(rho)))+2*(C0*x2*1.0001+np.exp(-.999/x2))+np.sqrt(x2/np.pi)*G*t1**2+2*erfc(np.sqrt(2*np.log(rho)))
    print('RESULT kappa<=1e-9: max of Dhat bound / (rho^-2 ln rho) for rho>=2000: %.2f (paper 130)'%(v*rho**2/np.log(rho)).max()); print('EXIT 0')
