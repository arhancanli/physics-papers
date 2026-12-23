# The points of Figure 1 by a separate floating-point integration (scipy, DOP853), without the code of programs 1, 2 and 3.
# Independent variable: s = (h_c-h)^(1/2) with the log-enthalpy h, from the centre (s=0) to the surface (h=0); unknowns r and m; pressure and density in closed form.
# usage: check_figure.py LOG     LOG: output of prog3_float.py figure; every line "curve NAME p_c X R Y M Z" is computed again and compared.
import sys,re,numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
c=2.99792458e10; G=6.67430e-8; RU=2.7e14; MSUN=c**3/(1.32712440018e26*(G*RU)**.5); KM=c/(G*RU)**.5/1e5; pi=np.pi
g=[1.58425,1.28733,.62223,1.35692,3.005,2.988,2.851]; R=[2.44034e7/RU,3.78358e11/RU,2.62780e12/RU,None,10**14.7/RU,1e15/RU]; K=[6.80110e-9*RU**(g[0]-1)]   # Read et al., Tables II and III, SLy
for i in range(3): K.append(K[i]*R[i]**(g[i]-g[i+1]))
K.append(10**34.384/c**2/RU/R[4]**g[4]); R[3]=(K[3]/K[4])**(1/(g[4]-g[3]))
for i in (4,5): K.append(K[i]*R[i]**(g[i]-g[i+1]))
a=[0.]
for i in range(6): a.append(a[i]+K[i]*R[i]**(g[i]-1)/(g[i]-1)-K[i+1]*R[i]**(g[i+1]-1)/(g[i+1]-1))
eps=lambda i,x:(1+a[i])*x+K[i]*x**g[i]/(g[i]-1)
enth=lambda i,x:np.log1p(a[i]+g[i]/(g[i]-1)*K[i]*x**(g[i]-1))      # h = ln((eps+p)/rho), zero at the surface since a_1 = 0
def fit(i): # p and eps on piece i as functions of h
    def f(h): x=max((np.expm1(h)-a[i])*(g[i]-1)/g[i]/K[i],1e-300)**(1/(g[i]-1)); p=K[i]*x**g[i]; return p,(1+a[i])*x+p/(g[i]-1)
    return f
def star(e0,pc): # e0: energy density at which the causal core begins, None: the fit alone
    n=6; top=None
    if e0:
        n=sum(eps(j,R[j])<e0 for j in range(6)); x0=brentq(lambda x:eps(n,x)-e0,R[n-1],e0,xtol=1e-16); p0=K[n]*x0**g[n]; h0=enth(n,x0)
        if pc>p0: hc=h0+.5*np.log((2*pc+e0-p0)/(e0+p0)); top=lambda h:((np.exp(2*(h-h0))*(e0+p0)-e0+p0)/2,(np.exp(2*(h-h0))*(e0+p0)+e0-p0)/2)
    if top is None: n=sum(K[j]*R[j]**g[j]<pc for j in range(n)); hc=enth(n,(pc/K[n])**(1/g[n]))
    seg=([(top,h0)] if top else [])+[(fit(j),enth(j-1,R[j-1]) if j else 0.) for j in range(n,-1,-1)]
    p,e=seg[0][0](hc); s=1e-4; r=s*(3/(2*pi*(e+3*p)))**.5; y=[r,4*pi/3*e*r**3]
    for eos,low in seg:
        def f(t,y): p,e=eos(hc-t*t); r,m=y; d=2*t*r*(r-2*m)/(m+4*pi*r**3*p); return [d,4*pi*r*r*e*d]
        t=(hc-low)**.5
        if t>s: q=solve_ivp(f,[s,t],y,method='DOP853',rtol=1e-11,atol=1e-15); assert q.success; y=list(q.y[:,-1]); s=t
    return y[0]*KM,y[1]*MSUN
if __name__=='__main__':
    worst={}
    for k,p,r,m in re.findall(r'curve (\S+) p_c (\S+) R (\S+) M (\S+)',open(sys.argv[1]).read()):
        x,y=star(None if k=='fit' else float(k.split('=')[1]),float(p)); w=worst.setdefault(k,[0,0.,0.]); w[0]+=1; w[1]=max(w[1],abs(x-float(r))); w[2]=max(w[2],abs(y-float(m)))
    for k,w in worst.items(): print('curve %-8s %d points, largest difference to program 3: R %.1e km, M %.1e solar masses'%(k,*w))
    print('RESULT check_figure','OK' if len(worst)==4 and all(w[1]<1e-4 and w[2]<1e-5 for w in worst.values()) else 'FAIL')
