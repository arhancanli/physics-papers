# Floating point, no proof. The exact term of order G^2 of the two-point function at m = 0 on (Z/L)^4: S = Z S_0 - G^2 S_0 R S_0 + O(G^3), Z = 1/(1+b).
# The signs of the diagrams are checked in torus_3.py. usage: second_order.py L (L = 16: 50 MB, L = 24: 130 MB)
import numpy as np, sys, math, resource
def order2(L):
    p=(2*np.arange(L)+1)*math.pi/L; z=np.fft.fftfreq(L,1/L).astype(int)      # z in [-L/2,L/2)
    s=np.sin(p); sh=lambda v,mu: v.reshape([-1 if i==mu else 1 for i in range(4)])
    A=sum(sh(s*s,mu) for mu in range(4))
    ph=np.exp(1j*math.pi*z/L)                                               # antiperiodic twist
    def ift(F):
        r=np.fft.ifftn(F)
        for mu in range(4): r*=sh(ph,mu)
        return r
    def ft(f):
        f=f.astype(complex)
        for mu in range(4): f=f*sh(ph.conj(),mu)
        return np.fft.fftn(f)
    par=sum(sh((z%2),mu).astype(np.int8)*np.ones((L,)*4,dtype=np.int8) for mu in range(4)); cls=sum((mu+1)*sh(z%2,mu)*np.ones((L,)*4,dtype=np.int8) for mu in range(4)).astype(np.int8)
    cls[par!=1]=0                                                          # class mu+1: only coordinate mu odd
    a=np.zeros((L,)*4)
    for mu in range(4):
        r=ift(1j*sh(s,mu)/A).real; a+=r
        assert abs(r[cls!=mu+1]).max()<1e-12
    print('L',L,'S0(e)',a[1,0,0,0],'(infinite lattice 1/4)')
    def shift(f,nu,e):                                                     # f(w - e*e_nu), antiperiodic
        g=np.roll(f,e,axis=nu); zz=z-e; wrap=(zz>=L//2)|(zz<-L//2)
        # index of w holds f(rep of w-e); representative changed by L gives a sign
        return g*sh(np.where(wrap,-1.0,1.0),nu)
    B=lambda nu,e: shift(np.where(cls-1>nu,-a,a),nu,e)                      # S0(e,w) as a function of w
    bub=np.zeros_like(a); crs=np.zeros_like(a)
    for nu in range(4):
        for e in (1,-1):
            Be=B(nu,e); Be2=Be*Be
            for mu in range(4):
                for f in (1,-1):
                    b2=shift(Be2,mu,-f); wrapfix=np.abs(b2)                 # square: periodic
                    bub-=a*wrapfix
                    crs-=shift(a,mu,-f)*shift(Be,mu,-f)*Be
    K=bub-crs
    print('three odd coordinates or even class: max |K| =',abs(K[cls==0]).max(),' max |K| =',abs(K).max())
    zs=[float((K*sh(z,mu)*(cls==mu+1)).sum()) for mu in range(4)]; print('z from the four directions',zs)
    k=[ft(K*(cls==mu+1))-zs[0]*(-1j)*sh(s,mu) for mu in range(4)]; d=[-1j*sh(s,mu) for mu in range(4)]
    dk=sum(d[m]*k[m] for m in range(4)); T=np.zeros_like(a)
    for mu in range(4): T+=ift((2*dk*d[mu]+A*k[mu])/A**2).real
    r=np.sqrt(sum(sh(z*z,mu) for mu in range(4))); l1=sum(sh(abs(z),mu) for mu in range(4)); ok=(np.maximum.reduce([sh(abs(z),mu)*np.ones_like(a) for mu in range(4)])<=L//3)
    print('sup |T|(1+|x|)^3.5 =',float((abs(T)*(1+r)**3.5)[ok].max()),' sup |T|(1+|x|)^5 =',float((abs(T)*(1+r)**5)[ok].max()))
    good=abs(K[cls==0]).max()<1e-12 and max(zs)-min(zs)<1e-9; sup=float((abs(T)*(1+r)**3.5)[ok].max())
    print('axis T(n):',['%d %.2e'%(n,T[n,0,0,0]) for n in range(1,L//2,2)]); print('axis K(n)*n^9:',['%d %.2e'%(n,K[n,0,0,0]*n**9) for n in range(1,L//3+1,2)])
    print('RESULT second order','PASS' if good and sup<0.32 else 'FAIL','Z = 1 - G/2 %+.4f G^2'%(.5-zs[0]),' rest / G^2 <= %.3f (1+|x|)^(-7/2)'%sup)
order2(int(sys.argv[1]))
print('MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
