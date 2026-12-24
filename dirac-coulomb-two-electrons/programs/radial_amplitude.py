# Radial amplitude a(k) of Section 9.5 (floating point): matrix element of 1/|x1-x2| between the 1s1s state and the pair s1/2(k), s1/2(2 E_1 - k), k > 1 + 2 E_1.
# One-electron radial Dirac-Coulomb equation with kappa = -1: G' = G/r+(k+1+nu/r)F, F' = -F/r-(k-1+nu/r)G; energy-normalised continuum functions
# (the normalisation is read off at a finite radius: relative error up to about 2e-4). Two integrals: formula (9.6) and the double integral with 1/max(r1,r2).
import numpy as np, sys, resource
from scipy.integrate import solve_ivp, cumulative_simpson, simpson
def cont(k,nu,rr):
    g=np.sqrt(1-nu*nu)
    r0=rr[0]*1e-3
    # behaviour at 0
    v=np.array([1.0,-nu/(1+g)])
    f=lambda t,y:(lambda r:[y[0]+(r*(k+1)+nu)*y[1],-y[1]-(r*(k-1)+nu)*y[0]])(np.exp(t))
    T=np.log(rr)
    s=solve_ivp(f,(np.log(r0),T[-1]),v*1.0,method='DOP853',t_eval=T,rtol=1e-11,atol=1e-14)
    G,F=s.y
    # amplitude at a large radius
    R=4000.0/max(abs(k),1)+rr[-1]
    f2=lambda r,y:[y[0]/r+(k+1+nu/r)*y[1],-y[1]/r-(k-1+nu/r)*y[0]]
    s2=solve_ivp(f2,(rr[-1],R),[G[-1],F[-1]],method='DOP853',rtol=1e-10,atol=1e-13)
    y=s2.y[:,-1]; E=abs((k+1+nu/R)*y[1]**2+(k-1+nu/R)*y[0]**2+2*y[0]*y[1]/R)
    p=np.sqrt(k*k-1); c=np.sqrt(p/(np.pi*E))
    return G*c,F*c
def main(nu,ks,n=24001):
    g=np.sqrt(1-nu*nu); tau=(1-g)/nu
    t=np.linspace(np.log(1e-9/nu),np.log(28/nu),n); r=np.exp(t)
    G0=r**g*np.exp(-nu*r); F0=-tau*G0; N=simpson((G0**2+F0**2)*r,x=t); G0/=np.sqrt(N);F0/=np.sqrt(N)
    out=[]
    for k in ks:
        k2=2*g-k
        G1,F1=cont(k,nu,r);G2,F2=cont(k2,nu,r)
        X1=tau*G1+F1;X2=tau*G2+F2
        a1=simpson(G0**2/r**2*X1*X2*r,x=t)/((k-g)*(k2-g))
        d1=G1*G0+F1*F0;d2=G2*G0+F2*F0
        q=cumulative_simpson(d2*r,x=t,initial=0); h=cumulative_simpson(d2,x=t,initial=0)
        phi=q/r+(h[-1]-h)
        a2=simpson(d1*phi*r,x=t)
        out.append((k,a1,a2))
    return out
if __name__=='__main__':
    for nu in (0.3,0.6,0.85):
        g=np.sqrt(1-nu*nu)
        ks=1+2*g+np.array([0.02,0.2,0.6,1.5,4,10,30])
        for k,a1,a2 in main(nu,ks): print('nu=%.2f k=%.4f single=%.8e double=%.8e k^2*a=%.5f'%(nu,k,a1,a2,k*k*a1))
    print('RESULT ok maxrss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)
