# separate program: lattice sums (Ewald) and D by a contour in the complex plane, from the unreduced response; one part per call: b2_contour.py t1|t2|t3|t5|t7
# only bound.py is shared, for the comparison with the bound
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import time, guard
mem=guard.rss
def check(): guard.check(90)
import numpy as np
from math import pi,erfc,exp,sqrt,hypot; from numpy.linalg import eigvalsh
sys.dont_write_bytecode=True; import bound
def lat(n,d=3):
    r=np.arange(-n,n+1); g=np.array(np.meshgrid(*[r]*d,indexing='ij')).reshape(d,-1).T; return g[(g**2).sum(1)<=n*n].astype(float)
BE=2.4
Zr=lat(4); Zr=Zr[(Zr**2).sum(1)>0]; Rn=np.sqrt((Zr**2).sum(1))
e1=np.array([erfc(BE*x) for x in Rn]); e2=2*BE/sqrt(pi)*np.exp(-(BE*Rn)**2)
A=e1/Rn**3+e2/Rn**2; Bq=3*e1/Rn**5+e2*(3/Rn**4+2*BE**2/Rn**2)
V=-A[:,None,None]*np.eye(3)+Bq[:,None,None]*np.einsum('ia,ib->iab',Zr,Zr)
GE=2*pi*lat(5)
def gh(x2):                              # uniform ball as a function of x^2 (complex allowed)
    x2=np.asarray(x2); out=np.empty_like(x2); s=abs(x2)<1e-2
    y=x2[s]; out[s]=1-y/10+y*y/280-y**3/15120; x=np.sqrt(x2[~s]); out[~s]=3*(np.sin(x)-x*np.cos(x))/x**3; return out
class Cr:
    def __init__(s,r0,N=14,N2=45): s.r0=r0; s.G=2*pi*lat(N); g=2*pi*lat(N2,2); s.G2=np.column_stack([g,np.zeros(len(g))])
    def M0(s,K):
        Q=K+GE; q2=(Q*Q).sum(1); c=4*pi*np.exp(-q2/(4*BE**2))/q2
        return (4*BE**3/(3*sqrt(pi)))*np.eye(3)-np.einsum('i,ia,ib->ab',c,Q,Q)+np.einsum('i,iab->ab',np.cos(Zr@K),V)
    def M(s,K,w):
        Q=K+s.G; q2=(Q*Q).sum(1); c=gh(q2*s.r0**2)**2/(q2-w*w)
        return s.M0(K)+4*pi*w*w*(c.sum()*np.eye(3)-np.einsum('i,ia,ib->ab',c/q2,Q,Q))
    def f(s,K,w,v,b,skip0=False,sg=1):  # sg=-1: complex conjugate of f continued analytically
        G=s.G2; 
        if skip0: G=G[(G**2).sum(1)>0]
        Q=K+G; q2=(Q*Q).sum(1); e=-Q/v; e=e+np.array([0,0,w]); c=sg*4j*pi*gh(q2*s.r0**2)/(q2-w*w)*np.exp(-1j*sg*(G[:,0]*b[0]+G[:,1]*b[1]))
        return (c[:,None]*e).sum(0)
def D(cr,ainv,w,v,b,nphi=8,nt=24,ph0=.21):   # (1/(4 pi^3)) Im int t dt dphi fbar N^-1 f, path below the real axis, unreduced response, no eigenvalues
    x,g=np.polynomial.legendre.leggauss(nt); n2=1+4*pi/(ainv-4*pi/3); s0=w*w*(n2-1/v**2)
    tc=sqrt(max(s0,0)); tm=max(2*tc,.5*w) if s0>0 else w; mid=tm/2*(1-.7j); tot=0
    for ph in (np.arange(nphi)+ph0)*2*pi/nphi:
        for a,c in ((0,mid),(mid,tm)):
            for xi,gi in zip(x,g):
                t=a+(c-a)*(xi+1)/2; K=np.array([t*np.cos(ph),t*np.sin(ph),w/v+0j])
                I=cr.f(K,w,v,b,sg=-1)@np.linalg.solve(ainv*np.eye(3)-cr.M(K,w),cr.f(K,w,v,b))
                tot+=(I*t*gi*(c-a)/2)
    return (tot*2*pi/nphi).imag/(4*pi**3)
def t1():
    global Cr,D
    rng=np.random.default_rng(2225)
    for _ in range(3):
        w,v=rng.uniform(.01,2),rng.uniform(.1,.99); k=np.append(rng.uniform(-9,9,2),w/v); d=k@k-w*w
        Ga=4*pi*(w*w*np.eye(3)-np.outer(k,k))/d; e=4j*pi*(np.array([0,0,w])-k/v)/d
        print('reciprocity',abs(Ga[2]-1j*w*e.conj()).max())
    cr=Cr(.2)
    print('static eig (pi,pi,0)',eigvalsh(cr.M0(np.array([pi,pi,0]))),'(pi,0,0)',eigvalsh(cr.M0(np.array([pi,0,1e-9]))),'(pi,pi,pi)',eigvalsh(cr.M0(np.array([pi,pi,pi]))).round(6))
    m=-9
    for _ in range(20000):
        K=rng.uniform(0,pi,3) if _%2 else np.array([pi,pi,0])-abs(rng.normal(0,.4,3))*np.array([1,1,-1]); m=max(m,eigvalsh(cr.M0(K))[-1])
    print('max static eig, 20000 K:',m)
    def T(K,r0): k2=K@K; return cr.M0(K)+4*pi*float(gh(np.array([k2*r0*r0]))[0])**2*np.outer(K,K)/k2
    mx=0;mt=0
    for _ in range(4000):
        r0=rng.choice([.5,.2,.05]); K=rng.normal(size=3); K*=.5*rng.uniform()**(1/3)/np.linalg.norm(K); e=rng.normal(size=3); e/=np.linalg.norm(e); h=2e-3
        mx=max(mx,np.linalg.norm((T(K+h*e,r0)+T(K-h*e,r0)-2*T(K,r0))/h**2,2)); mt=max(mt,np.linalg.norm(T(K,r0)-4*pi/3*np.eye(3),2)/(K@K))
    print('sup |d2T| sampled',mx,'(bound <=6.84);  |T-4pi/3|/K^2',mt,'(3.42)')
    x=np.linspace(1e-3,1,100001); y=(1-(1-x*x)**1.5)/x; print('max m(rho) r0/rho =',y.max(),'at',x[y.argmax()],'bound used 1.0219')
    for n in (1.5,2,2.42,2.8,3.0,3.2,3.3):
        print('n',n,[ (lambda r: 'outside' if r is None else f'{r[1]:.1e}')(bound.E(2*pi*.3/l,n,.2,.9,10.25)) for l in (400,700)])
    print('MB',mem())
def t2():
    global Cr,D
    rng=np.random.default_rng(77); t0=time.time()
    for r0 in (.4,.2,.1):
        cr=Cr(r0,10 if r0>.15 else 14)
        for (n,w,v,b) in ((1.5,.05,.9,(.31,-.12)),(1.5,.1,.75,(.03,.05)),(1.33,.05,.99,(.5,.5)),(2.0,.03,.6,(.1,.02)),(1.5,.05,.64,(.2,.1)),(2.0,.03,.3,(.1,.02)),(1.5,.05,.02,(.2,.4))):
            ai=4*pi/3+4*pi/(n*n-1); d=D(cr,ai,w,v,b); d2=D(cr,ai,w,v,b,8,24,.71); tau=1-1/(n*v)**2; e=bound.E(w,n,r0,v,bound.ebfield(r0,np.hypot(*b)))
            print(f'r0={r0} n={n} w={w} v={v} b={b}: D={d:.6f} ({d2:.6f}) tau+={max(tau,0):.6f} diff={d-max(tau,0):+.2e} bound +{e[1]:.1e} -{e[2]:.1e}',flush=True)
    print('MB',mem(),'s',time.time()-t0)
def t3():
    global Cr,D
    cr=Cr(.2,8,25); w=.05
    def zone(ais,ds,w,v,b,n):
        x=((np.arange(n)+.5)/n-.5)*2*pi; out=np.zeros((len(ais),len(ds)))
        for kx in x:
            for ky in x:
                K=np.array([kx,ky,w/v]); lam,U=np.linalg.eigh(cr.M(K,w)); c=abs(U.T@cr.f(K,w,v,b))**2
                for i,a in enumerate(ais):
                    for j,d in enumerate(ds): out[i,j]+=(c*d/((a-lam)**2+d*d)).sum()
        return out/n**2/pi
    ais=(6.5,5.6,5.2,4.9,4.5); ds=(.2,.1,.05)
    t0=time.time()
    for v,n in ((.05,64),(.02,64),(.2,64)):
        o=zone(ais,ds,w,v,(.3,.1),n)
        for a,r in zip(ais,o): nn=sqrt(1+4*pi/(a-4*pi/3)); print(f'w={w} v={v} 1/alpha={a} n={nn:.2f} v_c~{1/nn:.3f} umklapp floor {w/(2*pi-nn*w):.4f}: D at damping {ds}:',r.round(6))
    i0=4*pi/3+4*pi/1.25; om0=.05; fr=np.array([.3,.6,.78,.8,.85,.95,1.05,1.15,1.3])
    print('one-line atom: 1/alpha0',i0,' 5.45 reached at om/om0=',sqrt(1-5.45/i0),' 5.3536 at',sqrt(1-5.3536/i0),' 4pi/3 at',sqrt(1-4*pi/3/i0),' -8pi/3 at',sqrt(1+8*pi/3/i0))
    for q in fr:
        w=q*om0; a=i0*(1-q*q); o=zone((a,),(.2,.1),w,.5,(.3,.1),40)[0]; print(f'  om/om0={q}: 1/alpha={a:.2f} D(v=.5)=',o.round(6))
    print('MB',mem(),'s',time.time()-t0)
def t5():
    global Cr,D
    rng=np.random.default_rng(5)
    def br(K):
        q2=((K+GE)**2).sum(1); q2=q2[(GE**2).sum(1)>0]; k2=K@K; c=1/(4*BE**2)
        return (4*pi*np.exp(-c*q2)/q2).sum()-4*pi*(1-np.exp(-c*k2))/k2+(np.cos(Zr@K)*e1/Rn).sum()-2*BE/sqrt(pi)
    m=max(br(rng.uniform(0,pi,3)*rng.integers(0,2,3)+1e-6) for _ in range(8000)); m=max(m,max(br(rng.uniform(0,pi,3)) for _ in range(8000)))
    print('max of c(K)-4pi/K^2 sampled',m,'(bound <=-1.88, needed <=-0.63)')
    for r0 in (.5,.2,.05):
        cr=Cr(r0,16 if r0>.1 else 20,60); G=cr.G[(cr.G**2).sum(1)>0]; w=.1
        def U(K): Q=K+G; q2=(Q*Q).sum(1); c=gh(q2*r0*r0)**2/(q2-w*w); return 4*pi*(c.sum()*np.eye(3)-np.einsum('i,ia,ib->ab',c/q2,Q,Q))
        a=0;ff=0;um=0
        for _ in range(150):
            K=rng.normal(size=3); K*=.5*rng.uniform()**(1/3)/np.linalg.norm(K); e=rng.normal(size=3); e/=np.linalg.norm(e); h=.02
            a=max(a,np.linalg.norm((U(K+h*e)+U(K-h*e)-2*U(K))/h**2,2)); um=max(um,np.linalg.eigvalsh(U(rng.uniform(-pi,pi,3)))[-1])
            v=rng.uniform(.3,.99); ww=rng.uniform(.005,.1); K=np.append(rng.uniform(-.3,.3,2),ww/v); b=rng.uniform(-.5,.5,2)
            f1=cr.f(K,ww,v,b,skip0=True); f0=cr.f(np.array([0,0,0.]),0.,v,b,skip0=True); ff=max(ff,np.linalg.norm(f1-f0)*v/np.linalg.norm(K)/bound.PP[r0])
        print(f'r0={r0}: max U {um:.3f} (Ut {1.2015/r0:.3f}), |d2U| {a:.3f} (u2 {bound.U2[r0]}), |f1| v/(|K| p) {ff:.3f}')
    cr=Cr(.2,12); n=1.5; ai=4*pi/3+4*pi/(n*n-1)
    for w in (.1,.05):
        lo,hi=1.2*w,2*w
        for _ in range(60):
            k=(lo+hi)/2; g=np.linalg.eigvalsh(ai*np.eye(3)-cr.M(np.array([0,0,k]),w))[0]; lo,hi=(lo,k) if g>0 else (k,hi)
        nx=lo/w; print('w',w,'n_ax',nx,'eta',bound.consts(w,n,.2)['eta'],'D at v_c(1+x):',[(x,float(f'{D(cr,ai,w,(1+x)/nx,(.3,.1),6,40):.3e}')) for x in (-3e-3,-1e-3,1e-3,3e-3)])
    print('MB',mem())
def t7():
    global Cr,D
    cr=Cr(.2,6,20); w=.05; b=(.3,.1); ds=(.05,.025,.0125)
    for v in (.05,.2):
        for n in (100,160):
            x=((np.arange(n)+.5)/n-.5)*2*pi; o=np.zeros((2,3)); mx=-9
            for kx in x:
                for ky in x:
                    K=np.array([kx,ky,w/v]); lam,U=np.linalg.eigh(cr.M(K,w)); c=abs(U.T@cr.f(K,w,v,b))**2; mx=max(mx,lam[-1])
                    for i,a in enumerate((4.9,6.5)):
                        for j,d in enumerate(ds): o[i,j]+=(c*d/((a-lam)**2+d*d)).sum()
            print(f'v={v} grid {n}: max eigenvalue of M on the plane {mx:.4f}; 1/alpha=4.9: D={(o[0]/n**2/pi).round(3)}; 1/alpha=6.5: D={(o[1]/n**2/pi).round(4)} at damping {ds}',flush=True)
    print('MB',mem())
if __name__=="__main__":
    check(); globals()[sys.argv[1]]()
