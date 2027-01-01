# Self-consistent Hartree potential of an undoped graphene channel (0<x<L) between two metal contacts, under a metal LINE gate (width w, height h)
# and over a metal back gate (depth D). All conductors are real conductors at fixed VOLTAGE (boundary elements), dielectric constant kappa.
# Density: exact Green function of the open strip, Matsubara sum, two decaying solutions (never a growing one), minus the uniform sheet with the local potential.
# a' = q a - c b, b' = -q b - c a, c=(w+iU)/hv ; tr G(x,x) = i (a+ a- - b+ b-)/((a+ b- - b+ a-) hv).  Units meV, nm. U = potential energy of an electron.
import numpy as np, sys, resource
hv=658.212; kB=.0861733; e2=18095.1
def gl(a,b,n): x,w=np.polynomial.legendre.leggauss(n); return (a+b)/2+(b-a)/2*x,(b-a)/2*w
_t,_w=[np.concatenate(z) for z in zip(gl(0,5,40),gl(5,60,80))]
_x=np.linspace(0,30,3001); _D=np.array([((_t/(np.exp(_t-x)+1)-_t/(np.exp(_t+x)+1))*_w).sum() for x in _x])
def nuni(U,T): z=np.abs(U)/(kB*T); d=np.where(z<30,np.interp(z,_x,_D),z*z/2+np.pi**2/6); return -np.sign(U)*2*(kB*T)**2/(np.pi*hv*hv)*d
class Dev:
    def __init__(s,L=200.,w=20.,h=10.,D=20.,Uc=-100.,kap=4.9,T=4.,dx=2.,ext=200.):
        s.L,s.Uc,s.T,s.dx=L,Uc,T,dx; s.x=np.arange(dx/2,L,dx); s.N=len(s.x)
        q=[gl(0,.02,10),gl(.02,.1,12),gl(.1,.4,8),gl(.4,1.6,6)]; s.q=np.concatenate([a for a,_ in q]); s.wq=np.concatenate([a for _,a in q])
        n=np.arange(24); w0=np.pi*kB*T*(2*n+1); wc=2*np.pi*kB*T*24; y,g=gl(0,1,14); s.om=np.r_[w0,wc/y]; s.wo=np.r_[0*n+2*np.pi*kB*T,g*wc/y**2]
        cx=np.arange(1.5,ext,3.); xc=np.r_[-cx[::-1],L+cx]; xl=np.arange(-w/2+1,w/2,2.)+L/2
        X=np.r_[s.x,xc,xl]; Z=np.r_[0*s.x,0*xc,0*xl+h]; W=np.r_[0*s.x+dx,0*xc+3.,0*xl+2.]
        d=X[:,None]-X[None,:]; r2=d**2+(Z[:,None]-Z[None,:])**2; im=d**2+(Z[:,None]+Z[None,:]+2*D)**2
        K=e2/(2*np.pi*kap)*(.5*np.log(im)-np.where(r2>0,.5*np.log(np.where(r2>0,r2,1)),np.log(W)-1.5))*W[None,:]
        N=s.N; c=slice(N,None); s.nc,s.nl=len(xc),len(xl); A=np.linalg.solve(K[c,c],np.c_[np.eye(s.nc+s.nl),K[c,:N]]); s.G=K[:N,c]@A[:,:s.nc+s.nl]; s.K=K[:N,:N]-K[:N,c]@A[:,s.nc+s.nl:]
        S=np.sin(np.pi*np.outer(np.arange(1,N+1),s.x)/L); S/=np.linalg.norm(S,axis=1)[:,None]; s.chi=S.T@np.diag(np.pi*np.arange(1,N+1)/L/(4*hv))@S
    def ext(s,Ul,Ub): return Ub+s.G@(np.r_[np.full(s.nc,s.Uc),np.full(s.nl,Ul)]-Ub)
    def dens(s,U):
        q=s.q[:,None]; k=lambda V:(s.om[None,:]+1j*V)/hv
        def step(a,b,V,l):
            c=k(V); p=np.sqrt(q*q+c*c); t=np.tanh(p*l)/p; a,b=a+t*(q*a-c*b),b+t*(-q*b-c*a); m=1/np.maximum(abs(a),abs(b)); return a*m,b*m
        c=k(s.Uc); p=np.sqrt(q*q+c*c); lm=(c,q-p); rp=(c,p+q); N=s.N; H=s.dx/2; Lm=[];Rp=[None]*N
        for i in range(N): lm=step(*lm,U[i],H); Lm.append(lm); lm=step(*lm,U[i],H)
        n=np.zeros(N)
        for i in range(N-1,-1,-1):
            rp=step(*rp,U[i],-H); a,b=Lm[i]; g=1j*(rp[0]*a-rp[1]*b)/(rp[0]*b-rp[1]*a); c=k(U[i]); g=g+1j*c/np.sqrt(q*q+c*c)
            n[i]=4/np.pi**2/hv*(s.wq@g.real@s.wo); rp=step(*rp,U[i],-H)
        return n+nuni(U,s.T)
    def solve(s,Ul,Ub,U=None,tol=.05,itmax=60):
        Ve=s.ext(Ul,Ub); M=lambda U:np.linalg.inv(np.eye(s.N)+s.K@(s.chi+np.diag(2*abs(U)/(np.pi*hv*hv))))
        if U is None: U=np.linalg.solve(np.eye(s.N)+s.K@s.chi,Ve)
        X=[];F=[];P=M(U)
        for it in range(itmax):
            n=s.dens(U); f=Ve+s.K@n-U; e=abs(f).max()
            if e<tol: break
            f=P@f; X.append(U); F.append(f); X=X[-7:];F=F[-7:]
            if len(F)>1:
                dF=np.array([F[-1]-a for a in F[:-1]]).T; dX=np.array([X[-1]-a for a in X[:-1]]).T; g=np.linalg.lstsq(dF,f,rcond=1e-8)[0]; U=U+f-(dX+dF)@g
            else: U=U+.7*f
        return U,n,e,it
    def sigma(s,U,mu=0,T=None,ne=16):
        T=s.T if T is None else T; z,w=np.polynomial.legendre.leggauss(ne); E=2*kB*T*np.arctanh(z)+mu; w=w/2; Q=[gl(0,.03,40),gl(.03,.09,30)]; qq=np.concatenate([a for a,_ in Q])[:,None]; wq=np.concatenate([a for _,a in Q])
        tot=0;tot2=0
        for sg in (1,-1):
            q=sg*qq; ec=(E-s.Uc)[None,:]/hv; kk=np.sqrt(np.maximum(ec**2-q*q,1e-12)); ok=ec**2>q*q; uR=(kk*np.sign(ec)*np.sign(ec)+1j*q)/ec; uL=(-kk+1j*q)/ec
            if s.Uc>0: uR,uL=uL,uR
            a=np.ones_like(uR);b=uR.copy();lg=0
            for V in U[::-1]:
                e=(E-V)[None,:]/hv; p=np.sqrt(q*q-e*e+0j); p=np.where(abs(p)<1e-9,1e-9,p); C=np.cosh(p*s.dx); S=np.sinh(p*s.dx)/p; a,b=C*a-S*(q*a+1j*e*b),C*b-S*(-q*b+1j*e*a)
            al=(b-uL*a)/(uR-uL); t=np.where(ok,1/abs(al)**2,0); tot+=wq@t@w; tot2+=wq@t**2@w
        return 2*s.L/np.pi*tot,1-tot2/tot
def peakmb(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
G=lambda s,L:s*1000/L      # conductance of a strip 1000 nm wide, e^2/h
def trace(d,Ul,Ubs):
    r=[];U=None
    for Ub in Ubs:
        U,n,e,it=d.solve(Ul,Ub,U)
        if e>.2: U,n,e,it=d.solve(Ul,Ub)
        d.worst=max(getattr(d,'worst',0),e); m=abs(d.x-d.L/2); r.append((G(d.sigma(U)[0],d.L),U[m<d.w/2].mean(),U[(m>d.L/4-10)&(m<d.L/4+10)].mean()))
    return np.array(r).T
def peak(g):               # THE DEFINITION: a local maximum; ratio = peak / lowest value of the trace, on the worse side
    b=(0,0)
    for i in range(3,len(g)-3):
        if g[i]>=g[i-2:i+3].max(): b=max(b,(g[i]/max(g[:i].min(),g[i+1:].min()),i))
    return b
bad=0
def test(name,ok):
    global bad; bad+=not ok; print('%s: %s'%(name,'ok' if ok else 'FAIL'))
def control(name,accepted): global bad; bad+=bool(accepted); print('CONTROL %s: %s'%(name,'ACCEPTED' if accepted else 'refused'))
def study(name,Uls,Ubs,show=False,**a):
    d=Dev(**a); d.w=a.get('w',20.); g0=trace(d,0,Ubs)[0]; i0=int(g0.argmin()); best=None; rows={0:g0}
    for Ul in Uls:
        t=trace(d,Ul,Ubs); r,i=peak(t[0]); rows[Ul]=t[0]
        if best is None or r>best[0]: best=(r,i,Ul,t)
    r,i,Ul,t=best; g=t[0]; lo=max(g[:i].min(),g[i+1:].min()); h=(g[i]+lo)/2; j=i; k=i
    while j>0 and g[j]>h: j-=1
    while k<len(g)-1 and g[k]>h: k+=1
    print('%-34s| no line: lowest %.1f at %.0f mV | line %.0f mV: peak %.1f at %.0f mV, lowest left %.1f right %.1f, ratio %.2f, half width %.0f mV | potential under the line %.0f, in the strip %.1f meV | residual %.2f'%(name,g0[i0],Ubs[i0],Ul,g[i],Ubs[i],g[:i].min(),g[i+1:].min(),r,Ubs[k]-Ubs[j],t[1][i],t[2][i],d.worst)); sys.stdout.flush()
    if show:
        for u in show: print('TRACE line %4.0f mV: '%u+' '.join('%.2f'%z for z in rows[u]))
    return d,rows,best
if __name__=='__main__':
    d=Dev(Uc=0.); k=2*np.pi/40; V=2*np.cos(k*d.x)*np.sin(np.pi*d.x/d.L)**2; n=d.dens(V); z=(n@V)/(V@V)/(-k/(4*hv)); print('response to a weak wave, over -k/(4 hv): %.3f'%z); test('response',abs(z-1)<.03)
    d=Dev(Uc=-1000.); s=d.sigma(0*d.x,T=.05); b=d.sigma(np.where(abs(d.x-100)<10,60.2,0),T=.05)[0]; print('given potential: clean strip %.3f, F %.3f; square line of 60.2 meV %.3f'%(*s,b)); test('given potential',abs(s[0]-1.273)<.01 and abs(b-5.19)<.05)
    B=np.arange(-100,101,4.); P=np.arange(40,201,20.); base=dict(Uc=-100.,D=20.,h=10.)
    d,rows,best=study('base: contacts -100, D 20, h 10',P,B,(0,40,60,80,100,120,160),**base); Ul=best[2]
    print('SCAN at back gate %.0f mV, line 0 40 60 ... 200 mV: '%B[best[1]]+' '.join('%.1f'%rows[u][best[1]] for u in (0,*P)))
    U=d.solve(Ul,B[best[1]])[0]; Ve=d.ext(Ul,B[best[1]]); M=d.N//2; print('screening at the peak: outer potential in the middle %.1f meV, arrives %.1f'%(Ve[M],U[M]))
    print('POTENTIAL (at the peak, every 4 nm from the left contact): '+' '.join('%.1f'%z for z in U[::2])); i0=int(rows[0].argmin()); print('POTENTIAL0 (no line voltage, lowest point): '+' '.join('%.1f'%z for z in d.solve(0,B[i0])[0][::2]))
    control('graphene does not screen the line (outer potential arrives within 10 per cent)',abs(U[M]/Ve[M]-1)<.1); control('a peak (ratio 1.3) without line voltage',peak(rows[0])[0]>1.3)
    test('peak with the line, ratio above 1.3',best[0]>1.3)
    for T in (1.,10.): study('base at %g K'%T,(Ul,),B,**base,T=T)
    study('base, line of the other sign',-P,B,**base); study('contacts +100, line negative',-P,B,**{**base,'Uc':100.})
    for name,c in (('h 5',dict(h=5.)),('h 20',dict(h=20.)),('D 50',dict(D=50.)),('contacts -300',dict(Uc=-300.)),('L 100',dict(L=100.)),('L 300',dict(L=300.))): study(name,P,B,**{**base,**c})
    study('line 40 wide',np.arange(20,121,10.),B,**{**base,'w':40.})
    study('D 300, far back gate',P,np.arange(0,601,12.),**{**base,'D':300.,'ext':600.})
    study('gate 1 nm below (D 1.4)',np.arange(100,1001,50.),np.arange(-30,31,1.5),**{**base,'D':1.4})
    print('peak MB %.0f'%(peakmb() if sys.platform=='darwin' else peakmb()*1024)); print('RESULT ok' if not bad else 'RESULT FAILED')
