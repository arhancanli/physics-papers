# Second order in the interaction: w = number of excited neutrinos per neutrino, w = 2 S/N, S = || int_0^t Q_+(r) dr O ||^2. Floating point; not part of the proofs.
# Neutrinos only, two flavours, occupations .5 (1-p^2)^2 and .2 (1-p^2)^2 inside the unit ball, no neutrino above it, cut-off 3/2. Units P = 1, so mu = G_F P^3 = eps. Z = P L/(2 pi).
#  way C: direct sum over three momenta;   way D: position space on a Fourier grid;   way E: golden rule in infinite volume, Monte Carlo (first L -> infinity, then eps -> 0).
import numpy as np, itertools, sys, json, resource
from scipy import fft
KAP=1.5; dens=.7*4*np.pi*8/105/(2*np.pi)**3                              # n/P^3 of this start in infinite volume
F1=lambda p:.5*np.clip(1-p*p,0,None)**2
F2=lambda p:.2*np.clip(1-p*p,0,None)**2
def mem(limit=280):
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>limit: print('FAIL memory %.0f MB'%m); sys.exit(1)
    return m
def way_C(Z,eps,t,spin=True):
    m=int(KAP*Z)+1; z=np.array([v for v in itertools.product(range(-m,m+1),repeat=3) if 0<v[0]**2+v[1]**2+v[2]**2<=(KAP*Z)**2+1e-9]); q=np.linalg.norm(z,axis=1); p=q/Z; nh=z/q[:,None]; L=2*np.pi*Z
    o=4*m; tab=-np.ones((8*m+1,)*3,int); tab[tuple((z+o).T)]=np.arange(len(z)); F=[F1(p),F2(p)]; occ=np.where(F[0]+F[1]>0)[0]; S=0.
    for i in occ:
        for j in occ:
            k=tab[tuple((z[i]+z[j]-z+o).T)]; a=np.where(k>=0)[0]; b=k[a]; I2=(t*np.sinc((p[a]+p[b]-p[i]-p[j])*t/2/np.pi))**2
            ang=(1-(nh[a]*nh[b]).sum(1))/4*(1-nh[i]@nh[j])/4 if spin else 1/16
            for x in range(2):
                for y in range(2): S+=(4 if x==y else 2)*F[x][i]*F[y][j]*np.sum(ang*I2*(1-F[x][a])*(1-F[y][b]))
    return 2*S*(2*2**.5*eps)**2/L**6/(F[0].sum()+F[1].sum())
def way_D(Z,eps,t,h):
    M=int(KAP*Z); n=fft.next_fast_len(2*M+2*int(Z)+2); L=2*np.pi*Z; k=np.rint(np.fft.fftfreq(n)*n); X,Y,W=np.meshgrid(k,k,k,indexing='ij'); q=np.sqrt(X*X+Y*Y+W*W)
    sel=np.where((q>0)&(q<=KAP*Z+1e-9)); q=q[sel]; p=q/Z; nx,ny,nz=X[sel]/q,Y[sel]/q,W[sel]/q; del X,Y,W
    pi=[(1-nz)/2,(1+nz)/2,-(nx-1j*ny)/2,-(nx+1j*ny)/2]; F=[F1(p),F2(p)]     # projection on helicity -1: entries 11, 22, 12, 21
    def ker(a):
        r=[]
        for e in pi: A=np.zeros((n,n,n),complex); A[sel]=a*e; r.append(fft.ifftn(A,overwrite_x=True)*(n/L)**3)
        return r
    s=lambda A,B:((A[0]+A[1])*(B[0]+B[1])-(A[0]*B[0]+A[1]*B[1]+A[2]*B[3]+A[3]*B[2]))/2; x,wt=np.polynomial.legendre.leggauss(8); N=int(np.ceil(t/h))//8+1; e=np.linspace(0,t,N+1); tot=0.
    for a,b in zip(e[:-1],e[1:]):
        for xx,ww in zip(x,wt):
            tau=(a+b)/2+(b-a)/2*xx; ph=np.exp(-1j*p*tau); H=[ker(f*ph) for f in F]; h2=[s(H[0],H[0]),s(H[0],H[1]),s(H[1],H[1])]; del H; G=[ker((1-f)*ph) for f in F]
            c=4*(np.vdot(h2[0],s(G[0],G[0]))+np.vdot(h2[1],s(G[0],G[1]))+np.vdot(h2[2],s(G[1],G[1]))); del G,h2; tot+=ww*(b-a)/2*(t-tau)*c.real
    return 4*tot*(L/n)**3*(2*2**.5*eps)**2*L**3/(F[0].sum()+F[1].sum())
def way_E(reps=150,M=80000):                                              # w/(eps mu t) for L -> infinity, then eps -> 0; delta function of the energy solved for |p_a|
    rng=np.random.default_rng(5); T=[]
    def sph(): v=rng.normal(size=(M,3)); return v/np.linalg.norm(v,axis=1)[:,None]
    for _ in range(reps):
        di,dj,da=sph(),sph(),sph(); ri,rj=rng.random((2,M))**(1/3); Q=di*ri[:,None]+dj*rj[:,None]; En=ri+rj; Ka=(Q*da).sum(1); a=(En**2-(Q*Q).sum(1))/(2*(En-Ka)); pb=Q-da*a[:,None]; b=np.linalg.norm(pb,axis=1)
        w=a*a/abs(1+(a-Ka)/b)*(1-(di*dj).sum(1))/4*(1-(da*pb).sum(1)/b)/4*((a<KAP)&(b<KAP)); s=0
        for x,f in enumerate((F1,F2)):
            for y,g in enumerate((F1,F2)): s=s+(4 if x==y else 2)*f(ri)*g(rj)*(1-f(a))*(1-g(b))
        T.append(np.mean(s*w)*(4*np.pi/3)**2*4*np.pi)
    c=2*2*np.pi*8/(2*np.pi)**9/dens; return c*np.mean(T),c*np.std(T)/reps**.5
if __name__=='__main__':
    ok=True; d=0; E=(.1,.03,.01,.003,.001); T={}
    for Z in (1.5,2.,3.):
        for e in (.3,.1,.03,.01) if Z<3 else (.1,.01):
            c=way_C(Z,e,1/e); x=way_D(Z,e,1/e,.5); d=max(d,abs(x/c-1)); print('Z=%g eps=%g  way C %.10e  way D %.10e'%(Z,e,c,x),flush=True)
    ok&=d<1e-7; print('ways C and D agree: largest relative difference %.1e'%d); c=way_C(2.,.1,10.,False)
    a=abs(c/way_C(2.,.1,10.)-1)<1e-2; ok&=not a; print('CONTROL way C without the spinor factors agrees: %s'%('ACCEPTED' if a else 'refused'))
    r,dr=way_E(); u=r/(2**.5*dens); print('golden rule, infinite volume: w = (%.3e +- %.0e) eps mu t = (%.4f +- %.4f) eps mu_nu t;  n = %.5f P^3, mu_nu = %.5f mu'%(r,dr,u,dr/(2**.5*dens),dens,2**.5*dens))
    print('second-order w per eps and per flavour time (at mu t = 1): rows Z = P L/(2 pi), columns eps = '+' '.join(map(str,E)))
    for Z in (2,3,4,6,8,12):
        T[Z]=[]
        for e in E: T[Z].append(way_D(float(Z),e,1/e,1.)); mem()
        nZ=sum((F1(p)+F2(p)) for p in [np.sqrt(np.array([a*a+b*b+c*c for a in range(-Z,Z+1) for b in range(-Z,Z+1) for c in range(-Z,Z+1) if 0<a*a+b*b+c*c<=Z*Z]))/Z])
        rho=nZ.sum()/(2*np.pi*Z)**3; T[Z]=[(e,w,w/(2**.5*rho)) for e,w in zip(E,T[Z])]; print('Z=%-3d w(mu t=1): '%Z+' '.join('%.3e'%w for e,w,_ in T[Z])+'   w/(eps mu_nu t): '+' '.join('%.4f'%(v/e) for e,w,v in T[Z]),flush=True)
    a12=T[12][2][1]/.01/r-1; ok&=abs(a12)<.05; print('largest box at eps = .01 against infinite volume: relative difference %.3f'%a12)
    fl=[T[Z][4][1] for Z in (2,3,4,6,8,12)]; ok&=all(x>y for x,y in zip(fl,fl[1:])); print('at eps = .001 the number falls with the box: '+' '.join('%.2e'%x for x in fl))
    a=abs(T[2][4][1]/T[2][2][1]-.1)<.05; ok&=not a; print('CONTROL proportional to eps also in the small box Z=2: %s'%('ACCEPTED' if a else 'refused'))
    if len(sys.argv)>1: json.dump({'table':T,'golden_per_flavour_time':u,'golden':r},open(sys.argv[1],'w'))
    print('peak MB %.0f'%mem()); print('RESULT ok' if ok else 'RESULT FAIL')
