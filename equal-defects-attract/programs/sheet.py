# Infinite honeycomb sheet without electron repulsion, hopping t = 1: table of the paper.
# One momentum integral is done in closed form, the other by Gauss-Legendre with points graded to the Dirac points.
# B(s) = 2F(one) - F(none) - F(pair at s); B > 0 means attraction.
import numpy as np
import sys
NP,NW=160,120
def grid(n):
    global P,W,C
    x,w=np.polynomial.legendre.leggauss(n); x=(x+1)/2; w=w/2; P=[];W=[]
    for a,b in ((np.pi/3,0),(np.pi/3,np.pi/2),(2*np.pi/3,np.pi/2),(2*np.pi/3,np.pi)): P.append(a+(b-a)*x**5); W.append(abs(b-a)*5*x**4*w)
    P=np.concatenate(P); W=np.concatenate(W)/np.pi; C=np.cos(P)
grid(NP)
RES=[1,2,4,5,7,8,10,11,13,14]
def J(X):       # averages with 1/(|f|^2 - X), |f|^2 = 1 + 4C^2 + 4C cos(theta): on-site, along the bond direction, nearest equal sublattice
    E=1+4*C*C-X; r=np.sqrt(((1-2*C)**2-X)*((1+2*C)**2-X)+0j); r=np.where((r/E).real<0,-r,r); lam=-4*C/(E+r)
    I=lambda n: lam**abs(n)/r
    av=lambda f:(W*f).sum()
    ab=lambda j: av(I(2*j)+2*C*I(2*j+1))
    return np.array([av(I(0)),av(C*I(1))]+[ab((s-1)//3) if s%3==1 else ab(-(s+1)//3) for s in RES])
def G(z,t2=0.):  # z measured from the Dirac point; up to a sign that drops out in the squares below
    if t2==0: q=J(z*z); g,e,o=-z*q[0],-z*q[1],q[2:]
    else:        # (z + t2 X)^2 - X = t2^2 (X - X1)(X - X2)
        X=np.roots([t2*t2,2*z*t2-1,z*z]); q=[J(x) for x in X]; c=1/(t2*t2*(X[0]-X[1]))
        g,e=[c*((z+t2*X[0])*q[0][k]-(z+t2*X[1])*q[1][k]) for k in(0,1)]; o=c*(q[0][2:]-q[1][2:])
    return g,dict(zip(RES,o))|{'eq':e}
S=RES+['eq']
def integrand(om,mu,v,eps,w0=0.,t2=0.):   # site self-energy Sigma = w0 + v^2/(z-eps); missing site: infinite
    z=1j*om+mu; g,o=G(z,t2)
    d=g if v is None else g-(z-eps)/(w0*(z-eps)+v*v)
    return np.array([np.log(1-o[s]**2/d**2).real for s in S])
def B(mu=0.,v=None,eps=0.,T=0.,w0=0.,t2=0.):
    if T>0:    # 4 T sum over positive Matsubara frequencies; the tail behind the cut is c/om^2 and is added (only s = 1 has one)
        n=int(20/T); om=np.pi*T*(2*np.arange(n)+1); f=[integrand(o,mu,v,eps,w0,t2) for o in om]; cut=2*np.pi*T*n
        return 4*T*sum(f)+2/np.pi*f[-1]*om[-1]**2/cut
    y,q=np.polynomial.legendre.leggauss(NW); y=(y+1)/2; q=q/2; u=y**4; du=4*y**3*q; tot=0
    for a,b in zip(u,du):
        om=a/(1-a)
        if om>1e6 or om<1e-9: continue
        tot=tot+integrand(om,mu,v,eps,w0,t2)*b/(1-a)**2
    return 2/np.pi*tot
def show(n,b): print('%-52s'%n,' '.join('%7.4f'%t for t in b),flush=True); return dict(zip(S,b))
def extra():
    y,q=np.polynomial.legendre.leggauss(NW); y=(y+1)/2; q=q/2; cut=one=0
    for a,b in zip(y**4,4*y**3*q):
        om=a/(1-a)
        if 1e-9<om<1e6:
            X=J(-om*om+0j); gg=(om*X[0]).real; ab=X[2].real; cut-=2/np.pi*np.log((1-ab)**2+gg**2)*b/(1-a)**2; one-=2/np.pi*np.log(gg*om)*b/(1-a)**2
    k=2*np.pi*(np.arange(1200)+.5)/1200; e0=abs(1+np.exp(1j*k)[:,None]+np.exp(1j*k)[None]).mean()
    return cut,one,e0
if __name__=='__main__':
    bad=[]
    def must(c,t):
        print('   ','ok  ' if c else 'FAIL',t,flush=True)
        if not c: bad.append(t)
    mu=lambda d:(d*3*np.pi/3**.5)**.5      # doping d per site, linear density of states
    line=[s for s in S if s!='eq']; T300=.0258520/2.6
    print('%-52s'%'B / t at s =',' '.join('%7s'%s for s in S)); R={}
    for n,k in (('missing, neutral',{}),('missing, 300 K (t = 2.6 eV)',dict(T=T300)),('missing, T = .1',dict(T=.1)),('missing, doping .0003',dict(mu=mu(.0003))),('missing, doping .001',dict(mu=mu(.001))),
      ('missing, doping .003',dict(mu=mu(.003))),('missing, doping .01',dict(mu=mu(.01))),('missing, second neighbours .05',dict(t2=.05)),('missing, second neighbours .1',dict(t2=.1)),
      ('orbital v=2',dict(v=2.)),('orbital v=2, 300 K',dict(v=2.,T=T300)),('orbital v=2, doping .001',dict(v=2.,mu=mu(.001))),('orbital v=2, doping .003',dict(v=2.,mu=mu(.003))),('orbital v=2, second neighbours .1',dict(v=2.,t2=.1)),
      ('hydrogen (v=2, level -1/16)',dict(v=2.,eps=-1/16)),('hydrogen, 300 K',dict(v=2.,eps=-1/16,T=T300)),('hydrogen, carbon level shifted by -1',dict(v=2.,eps=-1/16,w0=-1.)),
      ('hydrogen, doping +.001',dict(v=2.,eps=-1/16,mu=mu(.001))),('hydrogen, doping -.001',dict(v=2.,eps=-1/16,mu=-mu(.001)))): R[n]=show(n,B(**k))
    c=extra(); print('one cut bond %.4f, one missing site %.4f, band energy per site -%.4f, bound per missing site in any cluster %.4f'%(*c,c[1]-c[2]))
    print('ASSERTIONS')
    for n in ('missing, neutral','missing, 300 K (t = 2.6 eV)','missing, T = .1','orbital v=2','orbital v=2, 300 K'):
        r=R[n]; must(all(r[s]>0 for s in line) and all(r[s]>r[s+3] for s in line if s+3 in r),n+': attraction at every s, falling in steps of three')
        T={'missing, 300 K (t = 2.6 eV)':T300,'missing, T = .1':.1,'orbital v=2, 300 K':T300}.get(n)
        if T:
            for s0 in (1,2):
                z=np.exp([r[s]/T for s in line if s%3==s0%3]); must(all(z[i]**2<z[i-1]*z[i+1] for i in range(1,len(z)-1)),n+', s0=%d: z strictly log-convex'%s0)
                must(all(np.diff(z,3)<0) and all(np.diff(z,2)>0),n+', s0=%d: second and third differences have the signs of moments'%s0)
    must(R['missing, neutral'][1]>c[0]>0,'floor: nearest pair binds more than one cut bond costs')
    print('CONTROLS: the same statements must be false when an assumption is broken')
    for n in ('missing, doping .0003','missing, doping .001','missing, doping .01','missing, second neighbours .05','missing, second neighbours .1','orbital v=2, second neighbours .1','hydrogen, doping +.001'):
        r=R[n]; must(not all(r[s]>0 for s in line),n+': repulsion appears, as it must; signs '+''.join('+' if r[s]>0 else '-' for s in line))
    a=B(); b=extra(); grid(240); NW=180; must(max(abs(a-B()))<2e-4 and max(abs(np.array(b)-np.array(extra())))<2e-3,'finer grids: change of the first row %.1e, of cut bond and missing site %.1e'%(max(abs(a-B())),max(abs(np.array(b)-np.array(extra())))))
    print('sheet.py:','ALL PASSED' if not bad else 'FAILED: '+'; '.join(bad)); sys.exit(bool(bad))
