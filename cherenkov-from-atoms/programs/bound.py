# the explicit error bound of Theorem D: E(omega, n, r0, v, e_b)
from math import pi,sqrt
CS=5.45; CT=3.42                                   # certified: a1_static.py (4.5977+2.23)/2
U2={.5:.84,.4:1.22,.3:1.62,.2:2.03,.1:2.49,.05:2.81}; PP={.5:5.18,.4:6.59,.3:8.89,.2:11.02,.1:14.86,.05:18.68}   # a2_constants.py
def consts(w,n,r0):
    b0=4*pi/(n*n-1); Ut=1.0012*1.2/r0
    bp=b0+4*pi/3-CS-Ut*w*w
    if bp<=0: return None
    np2=1+4*pi/bp; Km=w*sqrt(np2); out=None
    for it in range(4):
        if Km>0.5 or w>0.1: return None
        d0=CT*Km**2+Ut*w*w; b=b0-d0
        if b<=0: return None
        d1=(2*CT+w*w*U2[r0])*Km; d2=2*CT+w*w*U2[r0]
        eta=4*pi*(d0/(b0*b)+Km**2*r0**2/(5*b0))
        h1=2*Km*r0**2/5; h2=2*r0**2/5
        e1=4*pi*(h1/b+d1/b**2); e2=4*pi*(h2/b+2*h1*d1/b**2+d2/b**2+2*d1**2/b**3)
        if it==0 and eta>=np2-n*n: return None
        out=dict(b0=b0,b=b,eta=eta,e1=e1,e2=e2,Km=Km,np=sqrt(np2)); Km=min(Km,w*sqrt(n*n+eta))
    return out
def E(w,n,r0,v,eb):
    """returns (tau, upper error, lower error, eta, kappa); None outside the range"""
    c=consts(w,n,r0)
    if c is None: return None
    eta=c['eta']; kz=w/v; n2=n*n; tau=1-1/(n2*v*v)
    if 1/v**2>n2+eta: return tau,0,0,eta,0            # exactly dark
    m0=eta; m1=c['e1']+2*eta/kz; m2=c['e2']+4*c['e1']/kz+5.3*eta/kz**2; d=n2-eta
    S2=2*(m2*m0+m1**2)/d+(4*m0*m1**2+m0**2*m2)/d**2+2*m0**2*m1**2/d**3
    kap=w*w/2*(m2+S2)
    if kap>=1: return None
    a=eta/(n2-eta); z0=(eb+c['Km']*PP[r0])/(v*c['b']); zr=c['Km']*PP[r0]/(v*c['b']); q=sqrt(1+a*a)
    rho=w*z0*q+a; rr=min(rho,w*zr*q+a); et=eta/(v*v*n2*(n2-eta)); sm=sqrt(max(tau+et,0))
    cr=2*sqrt(2)*sqrt(1+kap)*sm*rr; tp=max(tau,0)
    hi=((tp+et)*(1+kap)+cr+2*rho**2)/(1-kap)-tp
    lo=tp-max(0,((tau-et)*(1-kap)-cr)/(1+kap)) if tau>et else tp
    return tau,hi,lo,eta,kap
def ebfield(r0,rho):                                  # bound of the averaged field of the lines: 2 m(rho)/rho
    x=rho/r0; m=1-(1-x*x)**1.5 if x<1 else 1; return 2*m/rho if rho>0 else 0
if __name__=='__main__':
    print('a=0.3 nm; error bound of D=w/(q^2 omega); path in the middle of the channel / worst path')
    for lam in (400,500,700):
        w=2*pi*.3/lam
        for n in (1.33,1.5,2.0,2.42):
            for r0 in (.5,.2,.05):
                c=consts(w,n,r0); row=[]
                for v in (.999,1.05/n):
                    for eb in (ebfield(r0,sqrt(.5)),2.05/r0): row.append(E(w,n,r0,v,eb)[1])
                print(f'lam={lam} n={n} r0={r0} w={w:.5f} eta={c["eta"]:.2e} n_+={c["np"]:.3f}  v=.999: {row[0]:.1e} {row[1]:.1e}  v=1.05c/n (FT {1-1/1.05**2:.4f}): {row[2]:.1e} {row[3]:.1e}')
