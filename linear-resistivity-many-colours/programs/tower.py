# The tower with equal weights: G_0 given, A_j = (G_0^2+...+G_{j-1}^2)/j, G_j = the solution of G = D(J^2 A_j G). Distance to the solution of G = D(J^2 G^3). J = 1, floating point.
import sys, resource, time
import numpy as np
bad=0; t0=time.time()
def setup(beta,m): n=np.arange(m); return (n+.5)*beta/m,(2*n+1)*np.pi/beta
def sines(s,beta): m=len(s); F=np.fft.ifft(s*np.exp(1j*np.pi*(np.arange(m)+.5)/m))*m; return (F*np.exp(1j*np.pi*np.arange(m)/m)).imag*beta/m
def back(g,w,beta): m=len(g); F=np.fft.ifft((g-1/w)*np.exp(1j*np.pi*np.arange(m)/m))*m; return .5+2/beta*(F*np.exp(1j*np.pi*(np.arange(m)+.5)/m)).imag
def D(s,w,beta): q=sines(s,beta); q[len(w)//2:]=0; return back(1/(w+q),w,beta)
def solve(f,G,w,beta,mix,eps,it):
    for i in range(it):
        N=D(f(G),w,beta); e=np.max(np.abs(N-G)); G=mix*N+(1-mix)*G
        if e<eps: return G
    raise SystemExit('RESULT FAILED: no convergence')
for beta,m,K in ((10,2**11,400),(100,2**13,400),(1000,2**14,1000)):
    tau,w=setup(beta,m); Gf=solve(lambda G:G**3,np.full(m,.5),w,beta,.3,1e-12,6000)
    s=sines(Gf**3,beta)[:m//2]; h=np.arcsinh(1); con=(4*np.pi)**-.25*np.sqrt(np.pi/np.sin(np.pi*tau/beta)); mid=np.abs(tau/beta-.5)<.4
    print('J/T=%d: scaled G_f against h on [.1,.9]: largest relative difference %.4f'%(beta,np.max(np.abs(np.sqrt(beta)*Gf[mid]/con[mid]-1))))
    for top,G0 in (('free',np.full(m,.5)),('split pair, energy J/2',.5*np.cosh(.5*(beta/2-tau))/np.cosh(.5*beta/2))):
        S=G0**2; G=G0; r={}; mark=[k for k in (1,3,10,30,100,200,400,1000) if k<=K]
        for j in range(1,K+1):
            A=S/j; G=solve(lambda G:A*G,G,w,beta,.5,1e-11,3000); S+=G*G
            if j in mark: r[j]=np.max(np.abs(G/Gf-1))
        print('   top: %-24s largest |G_j/G_f-1| at j='%top+' '.join('%d: %.1e'%(j,r[j]) for j in mark)); last=r[mark[-1]]
        ok=last<.03 and r[100]<r[10]; print(('ok    ' if ok else 'FAIL  ')+'level %d is close to the solution'%K); bad+=not ok
        far=r[1]<.02; print('CONTROL level 1 is already close: '+('ACCEPTED' if far else 'refused')); bad+=far
print('seconds %.0f peak MB %.0f'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
print('RESULT ok' if not bad else 'RESULT FAILED %d'%bad)
