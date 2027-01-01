# The ideal strip with a square line: closed formula at neutrality, against products of 2x2 matrices at any energy; temperature; doping; table in L/d.
# psi' = [[q, i e],[i e, -q]] psi, e=(E-V)/hv. Strip 0<x<L, heavily doped contacts, line of width d in the middle.
import numpy as np, sys, resource
hv=658.212; kB=.0861733; bad=0
def gl(a,b,n): x,w=np.polynomial.legendre.leggauss(n); return (a+b)/2+(b-a)/2*x,(b-a)/2*w
def closed(q,th,L,d,width=True):   # th = V d/hv; formula (2) of the paper. width=False: a line without width (Titov 2007)
    if not width: return 1/(np.cos(th)**2*np.cosh(q*L)**2+np.sin(th)**2)
    k=th/d; s=np.sqrt(k*k-q*q+0j); S=(np.sin(s*d)/s).real; C=np.cos(s*d).real; g=q*(L-d)
    return 1/((C*np.cosh(g)+q*S*np.sinh(g))**2+k*k*S*S)
def product(q,E,pieces):           # pieces from left to right: (length, V); contacts of infinite doping: right movers (1,1), left movers (1,-1)
    q=q[:,None]; a=np.ones((len(q),len(E)),complex); b=a.copy()
    for l,V in pieces[::-1]:
        e=(E[None,:]-V)/hv; p=np.sqrt(q*q-e*e+0j); p=np.where(abs(p)<1e-12,1e-12,p); C=np.cosh(p*l); S=np.sinh(p*l)/p
        a,b=C*a-S*(q*a+1j*e*b),C*b-S*(1j*e*a-q*b)
    return 4/abs(a+b)**2
Q=[gl(0,.03,60),gl(.03,.12,40)]; q=np.concatenate([a for a,_ in Q]); w=np.concatenate([a for _,a in Q])
def sigma(V,T,mu=0.,L=200.,d=20.,n=24,off=0.):
    x,g=np.polynomial.legendre.leggauss(n); E=mu+2*kB*T*np.arctanh(x) if T>0 else np.array([mu]); g=g/2 if T>0 else np.array([1.])
    P=[((L-d)/2+off,0.),(d,V),((L-d)/2-off,0.)]; t=product(q,E,P)+product(-q,E,P); return 2*L/np.pi*(w@t@g),1-(w@t**2@g if off==0 else np.nan)/(w@t@g)*.5
def scan(f,a,b,n=41):
    for _ in range(5): x=np.linspace(a,b,n); y=[f(z) for z in x]; i=int(np.argmax(y)); h=x[1]-x[0]; a,b=x[i]-h,x[i]+h
    return x[i],y[i]
def test(name,ok):
    global bad; bad+=not ok; print('%s: %s'%(name,'ok' if ok else 'FAIL'))
def control(name,accepted): global bad; bad+=bool(accepted); print('CONTROL %s: %s'%(name,'ACCEPTED' if accepted else 'refused'))
if __name__=='__main__':
    rng=np.random.default_rng(1); m=0;mt=0
    for _ in range(200):
        L=rng.uniform(50,400); d=rng.uniform(.02,.4)*L; th=rng.uniform(.1,6); qq=rng.uniform(0,8/L,20); t=product(qq,np.array([0.]),[((L-d)/2,0.),(d,th*hv/d),((L-d)/2,0.)])[:,0]
        m=max(m,abs(t/closed(qq,th,L,d)-1).max()); mt=max(mt,abs(t/closed(qq,th,L,d,False)-1).max())
    print('closed formula against the product, 4000 points: largest relative difference %.1e'%m); test('closed formula',m<1e-8); control('formula of a line without width used for a line with width',mt<1e-2)
    s,F=sigma(0.,0.); print('no line: sigma %.4f F %.4f'%(s,F)); test('clean strip 4/pi and 1/3',abs(s-4/np.pi)<1e-4 and abs(F-1/3)<1e-4)
    for T in (0,1,4,10,20): V,y=scan(lambda v:sigma(v,T)[0],40,80); print('T %2d K: best V %.1f meV, sigma %.3f, without line %.3f'%(T,V,y,sigma(0.,T)[0]))
    f=lambda a:' '.join('%.2f'%z for z in a); mu=np.arange(-12,13,3.)
    print('doping mu (meV)  :',f(mu)); a=[sigma(60.1,4,m)[0] for m in mu]; b=[sigma(0.,4,m)[0] for m in mu]; print('4 K, line 60.1   :',f(a)); print('4 K, without line:',f(b))
    test('peak with the line, dip without it',a[4]==max(a[2:7]) and b[4]==min(b)); v=np.arange(0,221,20.); c=[sigma(z,4)[0] for z in v]; print('4 K, neutral, line 0 to 220 in steps of 20 meV:',f(c))
    control('line of strength pi (V=%.1f) taken as a resonance'%(np.pi*hv/20),sigma(np.pi*hv/20,4)[0]>2*sigma(0.,4)[0])
    print('4 K, off centre by 0 10 20 30 40 50 60 70 80 nm:',f([sigma(60.1,4,off=o)[0] for o in range(0,81,10)]))
    print('4 K, sigma and F (thermal mean of T(1-T) over mean of T): resonance %.2f %.3f; no line, doped by 10 14 17 meV:'%sigma(60.1,4),' '.join('%.2f %.3f;'%sigma(0.,4,m) for m in (10,14,17)))
    for L in (100.,200.,400.,800.): V,y=scan(lambda v:sigma(v,1,L=L)[0],45,80); print('1 K, conductance of 1000 nm width, L %3.0f: resonance (V %.1f) %.1f, doped by 14 meV without line %.1f, neutral %.1f'%(L,V,y*1e3/L,sigma(0.,1,14.,L=L)[0]*1e3/L,sigma(0.,1,L=L)[0]*1e3/L))
    print('T=0: best strength theta=V d/hv and sigma for L/d:'); r=[]
    for z in (4,6,10,20,40,80):
        d=200./z; th,y=scan(lambda t:4*200/np.pi*(w@closed(q,t,200.,d)),1.5,2.6); r.append((z,y)); print('  L/d %3d theta %.3f sigma %.3f'%(z,th,y))
    print('  growth per factor e of L/d (last two): %.2f, %.2f'%tuple((r[i+1][1]-r[i][1])/np.log(2) for i in (3,4)))
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20/(1 if sys.platform=='darwin' else 1/1024))); print('RESULT ok' if not bad else 'RESULT FAILED')
