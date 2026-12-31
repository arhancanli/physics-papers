# Theorem 4, second program: made without use of the code of separation.py, by another AI agent. Units t = 1, T = 0.01, W = 0. Double precision; every value is widened by SL.
# Other quadrature: trapezoid rule, nodes k = pi i/n, i = 0..n (2n points per direction; error by Lemma 7.2). Other bound: for a fixed mu and an affine function l,
#   min over de in [a,b] and s >= 0 of g(mu,s;de)-l(de)  =  min over the two ends de = a, b of min over s,      because g is concave in de at fixed (mu,s).
# So only the ends of a cell are computed. At an end g is convex in s; sa < sb with dg/ds(sa) <= 0 <= dg/ds(sb) is TESTED; then min g >= max(g(sa)+(sb-sa) g'(sa), g(sb)-(sb-sa) g'(sb)).
import numpy as np
from scipy.optimize import brentq
T=.01; SL=1e-9
def nodes(n):
    c=np.cos(np.pi*np.arange(n+1)/n); w=np.ones(n+1)/n; w[0]=w[-1]=.5/n; i,j=np.triu_indices(n+1); return w[i]*w[j]*np.where(i==j,1,2),c[i]+c[j],(c[i]-c[j])**2
FINE=nodes(620); COARSE=nodes(210)     # the coarse nodes only propose mu and s
def parts(de,m,s,q): xi=m-2*de*q[1]; E=np.sqrt(xi*xi+4*s*q[2]); x=E/(2*T); return xi,E,np.where(x<1e-7,1/(2*T),np.tanh(x)/np.maximum(E,1e-300))
def g(de,m,s,J):                       # m = -mu; value and derivative in s
    xi,E,th=parts(de,m,s,FINE); return m*de-(FINE[0]*(E+2*T*np.log1p(np.exp(-E/T)))).sum()+4*s/J, 4/J-2*(FINE[0]*FINE[2]*th).sum()
def slope(de,m,s,J): return 4/J-2*(COARSE[0]*COARSE[2]*parts(de,m,s,COARSE)[2]).sum()
def m_of(de,s):
    def f(m): xi,E,th=parts(de,m,s,COARSE); return (COARSE[0]*xi*th).sum()-de
    return brentq(f,0,4*de+1,xtol=1e-11)
def saddle(de,J):                      # s = 0: the normal state
    if slope(de,m_of(de,0.),0.,J)>=0: return m_of(de,0.),0.
    s=brentq(lambda s:slope(de,m_of(de,s),s,J),0.,J*J,xtol=1e-12); return m_of(de,s),s
def doped(dt,J):                       # upper bound of the free energy per site of one trial state, entropy from the Fermi function; returns its doping, value
    m,s=saddle(dt,J); xi,E,th=parts(dt,m,s,FINE); w,S,G=FINE; f=1/(1+np.exp(E/T)); d2=(w*xi*th).sum(); K=(w*G*th).sum(); kappa=-.5*(w*xi*th*S).sum()
    ent=-2*(w*(f*np.log(np.maximum(f,1e-300))+(1-f)*np.log1p(-f))).sum(); return d2,-4*d2*kappa-J*s*K*K-T*ent+SL
class Test: worst=[-9.,9.,0]
def end(de,m,J,h,shift=1.):            # lower bound of min over s of g at one doping; refused (-inf) if the signs of the slopes are wrong
    if slope(de,m,0.,J)>=0:             # minimum at s = 0 if dg/ds(0) >= 0 (tested)
        g0,p0=g(de,m,0.,J); Test.worst[2]+=1; return g0-SL if p0-SL>=0 else -np.inf
    s=shift*brentq(lambda s:slope(de,m,s,J),0.,J*J,xtol=1e-12); a,b=s*(1-h),s*(1+h); ga,pa=g(de,m,a,J); gb,pb=g(de,m,b,J)
    if pa+SL>0 or pb-SL<0: return -np.inf
    Test.worst=[max(Test.worst[0],pa+SL),min(Test.worst[1],pb-SL),Test.worst[2]+1]; return max(ga+(b-a)*(pa-SL),gb-(b-a)*(pb+SL))-SL
def cover(a,b,J,dt,cells):
    d2,f=doped(dt,J); line=lambda de:-J/4+de/d2*(f+J/4); e=np.linspace(a,b,cells+1); v=9.; assert d2>b
    for x,y in zip(e[:-1],e[1:]): m=saddle((x+y)/2,J)[0]; v=min(v,end(x,m,J,.004)-line(x),end(y,m,J,.004)-line(y))
    return v-SL
if __name__=='__main__':
    ok=True
    for J,a,b,dt,cells in ((.3,.174,.30,.312,252),(.4,.25,.333,.342,166)):
        Test.worst=[-9.,9.,0]; v=cover(a,b,J,dt,cells); ok&=v>0 and Test.worst[2]==2*cells
        print(f'J={J} T={T} W=0: divided state lower for every doping in [{a},{b}], by at least {v:.2e} per site:','CERTIFIED' if v>0 else 'NOT CERTIFIED'); print(f'   slopes tested at both ends of all {cells} cells: largest at sa {Test.worst[0]:.2e} (<= 0), smallest at sb {Test.worst[1]:.2e} (>= 0)')
    J,de=.3,.19; m=saddle(de,J)[0]; lo=end(de,m,J,.004); d2,f=doped(.192,J); w=(lo+J/4-de/d2*(f+J/4))/(de*(d2-de)); ok&=w>1.25; print(f'J=0.3 doping 0.19: divided state (doped part {d2:.4f}) lower for every W/t < {w:.3f}')
    v=cover(.33,.34,.3,.345,20); print('CONTROL (doping .33 to .34 at J=.3, no separation expected):','refused' if v<=0 else 'ACCEPTED'); ok&=v<=0
    m=saddle(.25,.3)[0]
    for z,name in ((1.05,'sa above the minimum'),(.95,'sb below the minimum')): x=end(.25,m,.3,.004,z); print(f'CONTROL ({name}):','refused' if x==-np.inf else 'ACCEPTED'); ok&=x==-np.inf
    print('RESULT ok' if ok else 'RESULT FAIL')
