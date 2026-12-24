# The inequality (A.7) evaluated exactly on rings of four and six hard-core bosons: K = 1, zeta = 1, R = 0, alpha = 0, random weights and fluxes.
import numpy as np
from numpy.linalg import eigh,inv,norm,eigvalsh
rng=np.random.default_rng(3); sp=np.array([[0,1.],[0,0]])
def site(n,x): return np.kron(np.kron(np.eye(2**x),sp),np.eye(2**(n-x-1)))
def run(n,flux,c1,s,th1,steps=60):
    Sp=[site(n,x) for x in range(n)]; Sm=[a.T for a in Sp]; ph=np.full(n,flux/n)+0j; Ad=np.zeros((n,n),complex)
    for x in range(n): Ad[x,(x+1)%n]=np.exp(1j*ph[x].real); Ad[(x+1)%n,x]=np.exp(-1j*ph[x].real)
    def H(A): return -sum(np.exp(1j*A)*Sp[x]@Sm[(x+1)%n]+np.exp(-1j*A)*Sp[(x+1)%n]@Sm[x] for x in range(n))
    Ha=H(flux/n); e,v=eigh(Ha); E0=eigvalsh(H(0.))[0]; rho=np.outer(v[:,0],v[:,0].conj())
    La=2*np.eye(n)-Ad; W=rng.random(n)**rng.choice([.2,1,4]); W*=.999*eigvalsh(np.diag(W**-.5)@La@np.diag(W**-.5))[0]
    c0=1-2*c1; M=c0*np.eye(n)+c1*Ad; Z=M@np.diag(W)@M; N=s*Z.diagonal().real; dt=th1/steps; gain=noise=0.
    for k in range(steps):                      # theta runs downwards; midpoint rule; the state is evolved with the generator
        th=th1-(k+.5)*dt; emu=np.sqrt(1+th*N); G=(s*Z)/np.outer(emu,emu)
        def gen(r):                             # Schroedinger picture = same form (double commutators), Gamma_xy with S-_y, S+_x
            o=0
            for x in range(n):
                for y in range(n):
                    if abs(G[x,y])<1e-14: continue
                    c=lambda a,b:a@b-b@a; o=o-.25*G[x,y]*(c(Sp[x],c(Sm[y],r))+c(Sm[y],c(Sp[x],r)))
            return o
        k1=gen(rho); mid=rho+dt/2*k1; C=np.array([[np.trace(mid@(Sm[x]@Sp[y]+Sp[y]@Sm[x])).real*.5+.5j*np.trace(mid@(Sm[x]@Sp[y]+Sp[y]@Sm[x])).imag for y in range(n)] for x in range(n)])
        gain+=dt*np.trace((C/np.outer(emu,emu))@Z).real; noise+=dt*np.trace(inv(La-th*Z)@Z).real/(8*s); rho=rho+dt*gen(mid)
    E1=np.trace(rho@Ha).real
    return e[0],E0,E1,gain,noise,W.sum()
worst=9
for tr in range(60):
    n=4 if tr%3 else 6; fl=rng.uniform(.3,np.pi); c1=rng.uniform(0,.2); s=rng.choice([.1,.2,.5,1.]); th1=rng.choice([.1,.3,.6,.9])
    if n==6 and tr>20: n=4
    ea,E0,E1,g,no,w=run(n,fl,c1,s,th1); sl=(E1-E0)-(g-no); worst=min(worst,sl)
    if tr<8: print('n=%d flux=%.2f c1=%.2f s=%.1f th1=%.1f  E(A)-E(0)=%.4f  E1-E(0)=%.4f >= gain-noise=%.4f-%.4f=%.4f  slack %.4f'%(n,fl,c1,s,th1,ea-E0,E1-E0,g,no,g-no,sl))
print('smallest slack in 60 random cases: %.4f'%worst)
print('RESULT six_rings done')
