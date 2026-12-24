# Floating point only, a test and not a part of the proof: (1) raw solutions and eigenvalues at random points against the certified bounds of program 1; (2) time simulation (split step, own conventions)
import sys, os, json, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import explore as X
rng=np.random.default_rng(5); N=X.N; bad=0; wr=0; wd=0; cnt=0
for s in 'CDEABF':
    L=[json.loads(l) for l in open('logs/sweep_%s.jsonl'%s)]; q=np.load('data/sweep_%s.npz'%s)
    for i in rng.choice(len(L),4,replace=False):
        o=L[i]; t=rng.uniform(-1,1)*o['h']; z=o['z0']+t; U=q['U'][i]; g=U[0]+t*U[1]+t*t*U[2]; g=np.concatenate([g,np.zeros(max(0,N+1-len(g)))])[:N+1]
        a,_=X.newton(g,z); D=2*(abs(a[0]-g[0])+2*abs(a[1:]-g[1:]).sum()); wr=max(wr,D/o['r']); bad+=D>o['r']; u=X.syn(a)
        for par,nm in ((0,'even'),(1,'odd')):
            e=np.linalg.eigvals(X.L(u,z,par)); c=o[nm]['c']; cr=o[nm]['crit']; n=(e.real>=-c).sum(); bad+=n!=len(cr); cnt+=1
            for x in e[e.real>=-c]:
                k=min(cr,key=lambda y:abs(x-(y[0]+1j*y[1]))); dv=abs(x-(k[0]+1j*k[1])); wd=max(wd,(abs(x.real-k[0]-t*k[2]))/k[3]); bad+=abs(x.real-k[0]-t*k[2])>k[3]
print('RESULT raw check sectors',cnt,'violations',bad,'largest |u-Ubar|/r %.2f'%wr,'largest eigenvalue deviation / radius %.2f'%wd)
def sim(z,u,T,dt=2e-3,M=512):          # u_t = -(1+iz)u + i d u_xx + i|u|^2u + f, Strang splitting; linear part with the source solved exactly
    k=np.fft.fftfreq(M,1/M); lam=-(1+1j*z)-1j*X.d*k*k; E=np.exp(lam*dt/2); S=np.zeros(M,complex); S[0]=X.f*M*(E[0]-1)/lam[0]; out=[]
    for n in range(int(T/dt)):
        u=np.fft.ifft(E*np.fft.fft(u)+S); u=u*np.exp(1j*dt*abs(u)**2); u=np.fft.ifft(E*np.fft.fft(u)+S)
        if n%50==0: out.append(abs(u).max())
    return u,np.array(out)
M=512; x=2*np.pi*np.arange(M)/M; y=np.where(x>np.pi,x-2*np.pi,x)
for z in (7.0,5.2,4.6,9.6,9.75):
    zz=min(z,9.6); u0=X.bg(zz)+np.sqrt(2*zz)*np.exp(1j*np.arccos(min(1,np.sqrt(8*zz)/(np.pi*X.f))))/np.cosh(y*np.sqrt(zz/X.d)); a,_=X.newton((np.fft.fft(u0)/M)[:N+1],zz); b=np.zeros(M,complex); b[:N+1]=a; b[-N:]=a[1:][::-1]; st=np.fft.ifft(b)*M
    p=0.05*(np.cos(x)+1j*np.sin(3*x)+.5j*np.cos(7*x-1)); u,o=sim(z,st+p,60.)
    if z<=9.6:
        k=np.fft.fftfreq(M,1/M); sh=np.linspace(-.3,.3,2401); F=np.fft.fft(st)/M; G=np.fft.fft(u)/M; ds=min(np.linalg.norm(G-F*np.exp(-1j*k*s)) for s in sh)
    else: ds=float('nan')
    print('sim z=%.2f max|u| last 10 units: %.3f .. %.3f ; steady peak %.3f ; distance to a shifted pulse %.1e'%(z,o[-100:].min(),o[-100:].max(),abs(st).max(),ds),flush=True)
