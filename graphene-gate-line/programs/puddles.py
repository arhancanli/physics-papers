# Charge puddles: single strips, 200 nm long, 1000 nm wide, armchair side edges, 4 K, 24 random potentials per case. python puddles.py DEVICE_LOG
# Alternating layers. R=a+b, L=a-b. Potential layer: diagonal in y, phase exp(i e dx), no reflection. Kinetic layer: diagonal in q, t=1/cosh(q dx), r=-tanh(q dx),
# r'=tanh(q dx). Layers joined as scattering matrices. Both valleys on one circle of length 2W with the potential mirrored. <V V> = rms^2 exp(-r^2/(2 xi^2)), mean taken out.
# THE RULE, fixed before the runs: a strip shows a peak if its largest conductance at |mu|<=3 meV is at least 1.3 times the lowest value on EACH side (6 to 15 meV).
import numpy as np,sys,resource,time
hv=658.212;kT4=.0861733*4;L=200.;W=1000.;N=144;dx=4.;M=round(L/dx);x=(np.arange(M)+.5)*dx;y=np.arange(N)*2*W/N;j=np.fft.fftfreq(N,1/N);q=np.pi/W*(j+1/3)
F=np.exp(1j*np.outer(q,y))/np.sqrt(N); c=1/np.cosh(q*dx);h=np.tanh(q*dx);ch=1/np.cosh(q*dx/2);hh=np.tanh(q*dx/2)
def kin(t,u,c,h): # add a kinetic layer: r2=-h
    X=np.linalg.solve(np.eye(N)+u*h[None,:],np.c_[t,u]); return c[:,None]*X[:,:N],np.diag(h)+c[:,None]*X[:,N:]*c[None,:]
def G(V,E):       # V[x,y]; conductivity at T=0
    t=np.eye(N,dtype=complex);u=0*t;t,u=kin(t,u,ch,hh)
    for i in range(M):
        P=(F.conj()*np.exp(1j*(E-V[i])*dx/hv)[None,:])@F.T; t=P@t;u=P@u@P;t,u=kin(t,u,*((c,h) if i<M-1 else (ch,hh)))
    return 2*L/W*(abs(t)**2).sum()
def noise(g,rms,xi):
    n=int(np.ceil((L+8*xi)/dx));m=int(np.ceil((W+8*xi)/(2*W/N)));z=g.normal(size=(n,m));kx=2*np.pi*np.fft.fftfreq(n,dx);ky=2*np.pi*np.fft.fftfreq(m,2*W/N)
    f=np.fft.ifft2(np.fft.fft2(z)*np.exp(-(kx[:,None]**2+ky[None,:]**2)*xi**2/4)*xi**0).real; f=f/np.sqrt(np.mean(np.fft.ifft2(np.exp(-(kx[:,None]**2+ky[None,:]**2)*xi**2/2)).real[0,0]))
    a=f[:M,:N//2+1]; V=np.empty((M,N)); V[:,:N//2+1]=a; V[:,N//2+1:]=a[:,1:N//2][:,::-1]; V*=rms; return V-V[:,:N//2].mean()
gx,gw=np.polynomial.legendre.leggauss(3); nod=2*kT4*np.arctanh(gx); sig=lambda V,mu:sum(w/2*G(V,mu+e) for e,w in zip(nod,gw)); bad=0
line=60.1*np.clip((np.minimum(x+dx/2,L/2+10)-np.maximum(x-dx/2,L/2-10))/dx,0,1); mus=np.arange(-15,16,3.)
def test(name,ok):
    global bad; bad+=not ok; print('%s: %s'%(name,'ok' if ok else 'FAIL'))
def control(name,accepted): global bad; bad+=bool(accepted); print('CONTROL %s: %s'%(name,'ACCEPTED' if accepted else 'refused'))
pk=lambda R:(R[:,4:7].max(1)>=1.3*R[:,:4].min(1))&(R[:,4:7].max(1)>=1.3*R[:,7:].min(1))
f=lambda v:' '.join('%.1f'%z for z in v)
def case(name,prof,zero,rms,xi=50.,NS=24):
    A=[];B=[]
    for k in range(NS):
        V=noise(np.random.default_rng(777000+k),rms,xi); A.append([5*sig(V+prof[:,None],m) for m in mus]); B.append([5*sig(V+zero[:,None],m) for m in mus])
    A=np.array(A);B=np.array(B); a=A[:,4:7].max(1); print('%s, rms %g meV, length %g nm: conductance with line, largest at |mu|<=3: mean %.1f, %.1f to %.1f; without line at mu=0: mean %.1f; strips with a peak %d of %d, without line voltage %d'%(name,rms,xi,a.mean(),a.min(),a.max(),B[:,5].mean(),pk(A).sum(),NS,pk(B).sum()))
    print('  mean with line, mu -15 to 15:',f(A.mean(0)),'| without:',f(B.mean(0)),flush=True); return pk(A).sum(),pk(B).sum()
if __name__=='__main__':
    z=np.zeros((M,N)); c0=[G(z,1e-6),G(z+line[:,None],1e-6),sig(z+line[:,None],0)]; print('no puddles: clean %.3f, square line %.3f at 0 K, %.3f at 4 K (strip.py: 1.273 5.182 4.842)'%tuple(c0)); test('no puddles',abs(c0[0]-1.273)<.01 and abs(c0[1]-5.18)<.15 and abs(c0[2]-4.84)<.15)
    g=np.random.default_rng(5); s=np.array([noise(g,1.,20.) for _ in range(200)]); r=(s[:,:-5]*s[:,5:]).mean()/s.var(); print('noise of length 20 nm: rms %.3f, correlation at 20 nm %.3f (exp(-1/2)=0.607)'%(s.std(),r)); test('noise',abs(s.std()-1)<.05 and abs(r-.607)<.05)
    P=[np.array([float(w) for w in l.split(':')[1].split()]) for l in open(sys.argv[1]) if l.startswith('POTENTIAL')]
    o=0*x; n4=case('square line',line,o,4.); n7=case('square line',line,o,7.); m4=case('computed device',P[0],P[1],4.); m7=case('computed device',P[0],P[1],7.)
    test('square line, 4 meV: a peak in at least 21 of 24 strips',n4[0]>=21); control('a peak in every strip at 7 meV',n7[0]==24); control('the rule finds peaks in half of the strips without line voltage',max(n4[1],n7[1])>=12)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20/(1 if sys.platform=='darwin' else 1/1024))); print('RESULT ok' if not bad else 'RESULT FAILED')
