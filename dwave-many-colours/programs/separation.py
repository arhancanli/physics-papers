# Theorem 4: without the term W (n-mean)^2 the uniform state is not the minimiser. Units t = 1, T = 0.01. J' = 0.
# e(de) = min_d max_mu g,  g = -mu de - 2T <log 2cosh(E/2T)> + 4 d^2/J,  E^2 = (2 de (c1+c2)+mu)^2 + 4 d^2 (c1-c2)^2: free energy per site of the uniform state.
# LOWER bound of e: g at a fixed mu, convex in s = d^2, concave in de (Lemma 7.1). Its hypothesis dg/ds <= 0 at sa and >= 0 at sb is tested in EVERY cell; a cell where it fails is refused.  UPPER bound of the separated state: undoped dimers (-J/4) on a part of the plane,
# one trial state (tau',mu',d') of doping de'' on the rest: -J/4 + de (f'+J/4)/de'' + W de (de''-de). Midpoint rule: analytic in a strip, error below 1e-11 (Lemma 7.2); every value widened by SL.
import sys, numpy as np
from scipy.optimize import brentq, minimize_scalar
T=.01; SL=1e-9; n=560
def pts(n): c=np.cos(np.pi*(np.arange(n)+.5)/n); i,k=np.triu_indices(n); return np.where(i==k,1.,2.)/n**2,2*(c[i]+c[k]),(c[i]-c[k])**2
w,S,G2=pts(n); wc,Sc,Gc=pts(130)   # the coarse points only propose (mu,d^2); every bound is valid for any proposal
def strip(tau,d): y=d/tau; return 2*n*np.arcsinh(np.pi*T/tau/(2*np.sqrt(2)*np.sqrt(1+y*y)))
def lc(E): x=E/(2*T); return x+np.log1p(np.exp(-2*x))
def th(E): return np.where(E<1e-9,1/(2*T),np.tanh(E/(2*T))/np.maximum(E,1e-300))
def En(de,mu,s): return np.sqrt((de*S+mu)**2+4*s*G2)
def g(de,mu,s,J): return -mu*de-2*T*(w*lc(En(de,mu,s))).sum()+4*s/J
def solve(de,J):
    E=lambda mu,s:np.sqrt((de*Sc+mu)**2+4*s*Gc); f=lambda mu,s:(wc*(-(de*Sc+mu))*th(E(mu,s))).sum()-de; m=lambda s:brentq(f,-4*de,0,args=(s,),xtol=1e-12); sl=lambda s:4/J-2*(wc*Gc*th(E(m(s),s))).sum()
    if sl(0)>=0: return m(0),0.
    s=brentq(sl,0,(2*J)**2,xtol=1e-9); return m(s),s
SLOPE=[-9.,9.,0]   # largest upper bound of dg/ds at sa (must be <= 0), smallest lower bound of dg/ds at sb (must be >= 0), number of cells
def lower(da,db,J,mu,s,u=(0,0)):   # valid for every de in [da,db]; u: values at the ends of an affine function that is subtracted (the difference stays concave in de)
    sa,sb=.94*s,1.06*s+1e-9; xa,xb=da*S+mu,db*S+mu; lo=np.where(xa*xb>0,np.minimum(abs(xa),abs(xb)),0); hi=np.maximum(abs(xa),abs(xb)); La=(w*G2*th(np.sqrt(hi**2+4*sa*G2))).sum(); Lb=(w*G2*th(np.sqrt(lo**2+4*sb*G2))).sum()
    if s>0:
        ga,gb=4/J-2*La+SL,4/J-2*Lb-SL    # La <= Lambda at sa, Lb >= Lambda at sb, for every de in [da,db]
        if ga>0 or gb<0: return -np.inf  # hypothesis of Lemma 7.1 not verified: refused
        SLOPE[0]=max(SLOPE[0],ga); SLOPE[1]=min(SLOPE[1],gb); SLOPE[2]+=1
    Lu=(w*G2*th(np.sqrt(lo**2+4*sa*G2))).sum() if s>0 else (w*G2*th(lo)).sum(); sl=min(0,4/J-2*Lu-SL); return min(g(da,mu,sa if s>0 else 0,J)-u[0],g(db,mu,sa if s>0 else 0,J)-u[1])+sl*(sb-sa if s>0 else 0)-(1e9 if s==0 and sl<0 else 0)-SL
def trial(dt,J):
    mu,s=solve(dt,J); E=En(dt,mu,s); xi=-(dt*S+mu); q=th(E); de2=(w*xi*q).sum(); ka=-(w*xi*q*S).sum()/4; Lam=(w*G2*q).sum(); ent=2*(w*(lc(E)-E*E*q/(2*T))).sum(); return de2,-4*de2*ka-J*s*Lam**2-T*ent+SL
def gain(da,db,J,dt,tr,cells):   # lower bound of e(uniform) - e(separated) on [da,db], W = 0
    if tr[0]<=db: return -np.inf   # the doped part must have more holes than the mean, otherwise there is no divided state
    e=np.linspace(da,db,cells+1); out=[]
    for a,b in zip(e[:-1],e[1:]):
        mu,s=solve((a+b)/2,J); u=[-J/4+x*(tr[1]+J/4)/tr[0] for x in (a,b)]; out.append(lower(a,b,J,mu,s,u))
    return min(out)
if __name__=='__main__':
    ok=True; TR={.3:trial(.312,.3),.4:trial(.342,.4)}; print('strip exponent at the smallest T/tau:',round(strip(.36,.03),1),'(error factor e^-this)')
    for J,da,db,dt,cells in ((.3,.174,.30,.312,700),(.4,.25,.333,.342,500)):
        SLOPE[:]=[-9.,9.,0]; v=gain(da,db,J,dt,TR[J],cells); ok&=v>0 and SLOPE[2]==cells; print(f'J={J} T={T} W=0: separated state lower than the uniform one for every doping in [{da},{db}], by at least {v:.2e} per site:', 'CERTIFIED' if v>0 else 'NOT CERTIFIED')
        print(f'   hypothesis of Lemma 7.1 tested in {SLOPE[2]} of {cells} cells: largest value of dg/ds at sa {SLOPE[0]:.3f} (must be <= 0), smallest at sb {SLOPE[1]:.3f} (must be >= 0)')
    for J,des in ((.3,(.19,.22,.25,.28,.30)),(.4,(.28,.30,.32))):
        for de in des:
            mu,s=solve(de,J); lo=lower(de,de,J,mu,s); best=(-9,)
            for dt in np.arange(de+.004,de+.13,.006):
                tr=trial(dt,J); best=max(best,((lo-(-J/4+de*(tr[1]+J/4)/tr[0]))/(de*(tr[0]-de)),tr[0]))
            W,dd=best; W0=lo-(-J/4+de*(TR[J][1]+J/4)/TR[J][0])
            print(f'J={J} doping {de:.2f}: gain at W=0 >= {W0:.2e}; uniform state is not the minimiser for W/t < {W:.3f} (doped part {dd:.3f}); proved sufficient W/t > {8/J:.1f}')
    v=gain(.33,.34,.3,.312,trial(.345,.3),20); print('CONTROL (doping .33 to .34 at J=.3, no separation expected):','refused' if v<=0 else 'ACCEPTED'); ok&=v<=0
    mu,s=solve(.25,.3)
    for f,name in ((1.2,'sa above the minimum, dg/ds at sa positive'),(.8,'sb below the minimum, dg/ds at sb negative')):
        x=lower(.25,.2502,.3,mu,f*s); print(f'CONTROL ({name}):','refused' if x==-np.inf else 'ACCEPTED'); ok&=x==-np.inf
    print('RESULT ok' if ok else 'RESULT FAIL')
