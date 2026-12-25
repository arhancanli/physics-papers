"""Program B2, written separately from A1 and A2, in the variables a, a^*, b, b^* (Runge-Kutta in the interaction picture).  Two cavity modes, two channels, strong coupling,
atoms WITH and WITHOUT time reversal.  Absorption is measured by sending the packet f sqrt(n) into the hole.  Nothing stationary is used."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard
import numpy as np
n=700; vm=9.0; x0,w0=np.polynomial.legendre.leggauss(n); nu=(x0+1)*vm/2; wt=w0*vm/2
Om=np.array([1.0,1.45]); so=np.sqrt(Om)
def model(theta,hole,cp):
    # two baths: B_k = sum_s int (c_ks a_s + conj c_ks a_s^*), J = sum_s c_s c_s^+  ; theta = relative phase between the modes (0: time reversal)
    prof=[np.sqrt(cp*0.55*nu*np.exp(-(nu/1.6)**2/1)), np.sqrt(cp*0.35*nu**3*np.exp(-(nu/2.1)**2))]
    vec=[np.array([1.0,0.8*np.exp(1j*theta)]),np.array([0.5,-1.0*np.exp(-0.6j*theta)])]
    c=np.stack([vec[s][:,None]*prof[s][None,:]*np.sqrt(wt) for s in (0,1)],1)    # k,s,nu
    kp=np.stack([np.array(hole)[:,j][:,None]*np.sqrt((2/np.pi)*np.exp(-(nu/5.)**2)*wt)[None,:] for j in (0,1)],1)   # k,j,nu
    return c,kp
class Net:
    def __init__(s,c,kp): s.c,s.kp=c,kp; s.G0=np.einsum('kjn,ljn->kl',kp,kp); s.h=kp*np.sqrt(nu/2)
    # classical equations: x'=p; p'=-Om w - G0 x - h(b+b*); w = Om x + so^-1 B; a' = -i nu a - i conj(c).(w/so); b' = -i nu b - i h.x
    def row(s,X,P,U,V,F,Hh,t):       # derivative of the row vector (coefficients of x,p,a,a*,b,b*) in the interaction picture
        e=np.exp(-1j*nu*t); 
        # l M: collect the coefficient of each variable.  l_p p' + l_a a' + ...  ; a,a*,b,b* coefficients rotate: true = U e^{..}
        Ut,Vt=U*e,V*e.conj(); Ft,Ht=F*e,Hh*e.conj()
        cw=-Om*P + (-1j*np.einsum('ksn,sn->k',s.c.conj(),Ut)+1j*np.einsum('ksn,sn->k',s.c,Vt))/so     # coefficient of w
        dX=cw*Om - s.G0@P + (-1j*np.einsum('kjn,jn->k',s.h,Ft)+1j*np.einsum('kjn,jn->k',s.h,Ht))
        dP=X.copy(); cB=cw/so
        dU=np.einsum('k,ksn->sn',cB,s.c)*e.conj(); dV=np.einsum('k,ksn->sn',cB,s.c.conj())*e
        hb=-np.einsum('k,kjn->jn',P,s.h)
        return dX,dP,dU,dV,hb*e.conj(),hb*e
    def back(s,F0,t,dt=0.02):        # functional sum F0 b at time t -> coefficients at time 0
        y=[np.zeros(2,complex),np.zeros(2,complex),np.zeros((2,n),complex),np.zeros((2,n),complex),F0.astype(complex),np.zeros((2,n),complex)]
        N=int(round(t/dt)); T=0.
        for _ in range(N):
            f=lambda z,u: s.row(*z,u)
            k1=f(y,T); k2=f([a+dt/2*b for a,b in zip(y,k1)],T+dt/2); k3=f([a+dt/2*b for a,b in zip(y,k2)],T+dt/2); k4=f([a+dt*b for a,b in zip(y,k3)],T+dt)
            y=[a+dt/6*(p+2*q+2*r+z) for a,p,q,r,z in zip(y,k1,k2,k3,k4)]; T+=dt
        e=np.exp(-1j*nu*t); return y[0],y[1],y[2]*e,y[3]*e.conj(),y[4]*e,y[5]*e.conj()
    def fwd(s,b0,t,dt=0.02):         # classical signal b0 (j,nu) sent in; returns outgoing b at time t
        x=np.zeros(2);p=np.zeros(2);A=np.zeros((2,n),complex);b=b0.astype(complex); T=0.
        def f(z,u):
            x,p,A,b=z; e=np.exp(-1j*nu*u); At,bt=A*e,b*e
            B=2*np.einsum('ksn,sn->k',s.c,At).real; w=Om*x+B/so
            return p,-Om*w-s.G0@x-2*np.einsum('kjn,jn->k',s.h,bt).real,-1j*np.einsum('ksn,k->sn',s.c.conj(),w/so)*e.conj(),-1j*np.einsum('kjn,k->jn',s.h,x)*e.conj()
        y=[x,p,A,b]
        for _ in range(int(round(t/dt))):
            k1=f(y,T); k2=f([a+dt/2*q for a,q in zip(y,k1)],T+dt/2); k3=f([a+dt/2*q for a,q in zip(y,k2)],T+dt/2); k4=f([a+dt*q for a,q in zip(y,k3)],T+dt)
            y=[a+dt/6*(p_+2*q+2*r+z) for a,p_,q,r,z in zip(y,k1,k2,k3,k4)]; T+=dt
        return y[3]
def packet(v0,sig,j):
    f=np.exp(-(nu-v0)**2/(4*sig**2))*np.sqrt(wt); f/=np.linalg.norm(f); F=np.zeros((2,n)); F[j]=f; return F
def main():
    t0,t,sig=60.,120.,0.09
    for name,theta,cp in (('time reversal',0.,1.6),('no time reversal',1.3,1.6)):
        c,kp=model(theta,[[0.9,0.25],[-0.35,0.8]],cp); net=Net(c,kp)
        J0=2*np.einsum('ksn,lsn->kl',c,c.conj()/nu).real; chi=np.linalg.norm(J0/np.sqrt(np.outer(Om,Om)),2); chih=np.linalg.norm(net.G0/np.outer(Om,Om),2)
        print('--- %s: chi %.2f, chi_h %.2f'%(name,chi,chih),flush=True); worst=wsum=0
        for beta in (2.,6.):
            nB=1/np.expm1(beta*nu)
            for v0 in (0.6,1.2,1.9):
                em=[];ab=[];hot=[];wB=[]
                for j in (0,1):
                    f=packet(v0,sig,j)
                    X,P,U,V,F,H=net.back(f*np.exp(-1j*nu*t0),t) if False else net.back(f*np.exp(-1j*nu*t0)*np.exp(1j*nu*t),t)
                    # <B^* B> with B = X x + P p + U a + V a* + F b + H b*  (a thermal, b vacuum, light mode: vacuum or excited)
                    sB=np.sqrt(nB); e=(np.abs(U)**2*nB+np.abs(V)**2*(nB+1)).sum()+(np.abs(H)**2).sum()
                    lx=lambda r,s_: sum(abs(X[k])**2*r[k]/(2*Om[k])+abs(P[k])**2*s_[k]*Om[k]/2 - (np.conj(X[k])*P[k]).imag for k in (0,1))
                    em.append(e+lx((1,1),(1,1))); hot.append(e+lx((40,3),(3,40)))
                    out=net.fwd(f*sB*np.exp(1j*nu*t0),t); ab.append((f[j]**2*nB).sum()-(np.abs(out)**2).sum())   # signal f sqrt(n_B): absorbed number = int |f|^2 n_B a_j
                r=[em[j]/ab[j]-1 for j in (0,1)]; bb=[(packet(v0,sig,0)[0]**2*nB).sum()]*2
                print('beta %g nu %.1f | emitted %.4e %.4e (hot start %.4e %.4e) | absorbed fraction %.4f %.4f | emitted/(absorbed x Bose)-1: %.1e %.1e | same for the sum over channels %.1e'%(beta,v0,*em,*hot,ab[0]/bb[0],ab[1]/bb[1],r[0],r[1],sum(em)/sum(ab)-1),flush=True)
    print('RESULT done')

if __name__=='__main__': main()
