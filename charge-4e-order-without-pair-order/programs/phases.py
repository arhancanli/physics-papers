# Program B, independent of A: wave functions on a grid of phases, kinetic energy by FFT, ground state by imaginary time (Strang) at T=0,
# observables by sums over angles. Three islands in a ring. No charge blocks, no matrices. Ising side by imaginary time as well.
import numpy as np, resource
G=16; th=2*np.pi*np.arange(G)/G; n=np.fft.fftfreq(G,1/G); t=np.meshgrid(th,th,th,indexing='ij'); N=np.meshgrid(n,n,n,indexing='ij')
pairs=((0,1),(1,2),(2,0))
def ground(U,D,J,K,q,a):
    kin=sum(U*(N[i]-q[i])**2+D*(np.abs(N[i])%2) for i in range(3)); f=[0,0,a]
    pot=-sum(J*np.cos(2*(t[x]-t[y]-f[k]))+K*np.cos(t[x]-t[y]-f[k]) for k,(x,y) in enumerate(pairs))
    psi=np.ones((G,)*3,complex)*(1+.1*np.cos(t[0])); 
    psi=psi*np.exp(1j*sum(np.rint(q[i])*t[i] for i in range(3)))+.05*np.exp(1j*t[0])+.05
    for h,s in ((.05,500),(.01,900),(.002,900)):
        ep,ek=np.exp(-h*pot/2),np.exp(-h*kin)
        for _ in range(s):
            psi=ep*np.fft.ifftn(ek*np.fft.fftn(ep*psi)); psi/=np.sqrt((abs(psi)**2).sum())
    E=(np.conj(psi)*np.fft.ifftn(kin*np.fft.fftn(psi))).sum().real+(pot*abs(psi)**2).sum(); r=abs(psi)**2
    return E,(r*np.cos(t[0]-t[1])).sum(),(r*np.cos(2*(t[0]-t[1]))).sum()
def tfim(K,Gm,s):
    S=np.array([[1-2*(i>>k&1) for k in range(3)] for i in range(8)]); d=-K*(S[:,0]*S[:,1]+S[:,1]*S[:,2]+s*S[:,2]*S[:,0]); v=np.ones(8)/8**.5+.01*np.arange(8)
    H=lambda v:d*v-Gm*sum(v[np.arange(8)^(1<<k)] for k in range(3))
    for _ in range(60000): v=v-.01*H(v); v/=np.linalg.norm(v)
    return v@H(v),(v*v*S[:,0]*S[:,1]).sum()
rng=np.random.default_rng(7); bad=0
for c in range(6):
    U,J,K=rng.uniform(.8,1.5),rng.uniform(.2,1),rng.uniform(.05,.3); q=np.zeros(3) if c<3 else rng.uniform(-.9,.9,3); D=U+4*K+rng.uniform(.5,2)
    E0,p,f=ground(U,D,J,K,q,0); E1,_,_=ground(U,D,J,K,q,np.pi); _,_,f0=ground(U,60.,J,0,np.zeros(3),0)
    m=D-U; A=np.ones((3,3))-np.eye(3); w,v=np.linalg.eigh(A); B=((v*(1-2*K*w/m)**-.5)@v.T)[0,1]
    I0,Ci=tfim(K,D/2,1); I1,_=tfim(K,D/2,-1)
    ok=p<=B+1e-6 and f>=f0-1e-4 and E1-E0>=-1e-6 and (c>=3 or (p<=Ci+1e-6 and E1-E0<=I1-I0+1e-6)); bad+=not ok
    print(f'{"q=0 " if c<3 else "q any"} pair {p:.5f} <= loop {B:.5f}, Ising {Ci:.5f}; quartet {f:.5f} >= {f0:.5f}; E(h/4e)-E(0) {E1-E0:.6f} (Ising wall {I1-I0:.6f}) {"ok" if ok else "VIOLATION"}')
print('violations',bad,'peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
