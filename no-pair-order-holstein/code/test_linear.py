# Tests of Section 10 (Theorem A) in ordinary floating point; they could have refuted single steps, they are NOT proofs. kappa = 1.
# 1 static inequality: F(M_ext) - k F(M_G) <= sum_b [ln 2 + (beta/2)(sqrt(sigma_b^2+tau^2) + sqrt(D^2+tau^2) - D)], F(M) = Tr ln 2cosh(beta M/2);
#   search over levels, signs of the hopping and vectors e_b for the worst case; a bound that is wrong on purpose must be exceeded.
# 2 amplitudes K_A with |A| = 2, 3: static levels sigma, dynamic fields v, good sites with |sigma| >= g and |v| <= eps.
# 3 one site: E exp(int|v|) and P(sup|v| > eps) by sampling.  4 one site: static part by quadrature.
import numpy as np, math, resource
rng=np.random.default_rng(1); np.seterr(all='ignore')      # some LAPACK builds raise spurious warnings; values that are not finite are counted
F=lambda M,b: np.logaddexp(.5*b*np.linalg.eigvalsh(M),-.5*b*np.linalg.eigvalsh(M)).sum()
def graph(n,dens):
    t=np.zeros((n,n))
    for i in range(1,n):
        j=rng.integers(0,i); t[i,j]=t[j,i]=rng.uniform(.3,1)
    for _ in range(int(dens*n)):
        i,j=rng.choice(n,2,replace=False); t[i,j]=t[j,i]=rng.uniform(.3,1)
    S=rng.choice([-1,1],(n,n)); S=np.triu(S,1); S=S+S.T
    return t*S/np.abs(t).sum(1).max()
def lhs(sig,t,A,G,E,b,g,tau2,wrong=False):
    m=E.shape[1]; MG=np.diag(sig[G])-t[np.ix_(G,G)]
    s=E@E.T; MA=np.diag(sig[A])-s*t[np.ix_(A,A)]
    T=np.concatenate([t[np.ix_(G,A)]*E[:,j][None] for j in range(m)],0) if len(G) else np.zeros((0,len(A)))
    Mx=np.block([[MA,-T.T],[-T,np.kron(np.eye(m),MG)]]) if len(G) else MA
    D=g-1; L=F(Mx,b)-(m*F(MG,b) if len(G) else 0)
    if wrong: return L, sum(math.log(2)+.5*b*math.sqrt(x*x+tau2/4) for x in sig[A])      # wrong on purpose: tau^2/4, no delta
    return L, sum(math.log(2)+.5*b*(math.sqrt(x*x+tau2)+math.sqrt(D*D+tau2)-D) for x in sig[A])
best=-9e9; viol=0; ctl=-9e9
for trial in range(250):
    n=rng.integers(3,12); t=graph(n,rng.choice([0,.5,1.5])); tau2=(t**2).sum(1).max(); g=rng.choice([1.02,1.1,1.3,2]); b=rng.choice([1,5,30,200])
    na=rng.integers(1,min(5,n)); p=rng.permutation(n); A,G=p[:na],p[na:]; m=rng.integers(1,4)
    sig=rng.choice([-1,1],n)*(g+rng.choice([0,1],n)*rng.exponential(.5,n)); sig[A]=rng.uniform(-g,g,na)
    E=rng.normal(size=(na,m)); E/=np.linalg.norm(E,axis=1)[:,None]
    def val(sig,E): l,r=lhs(sig,t,A,G,E,b,g,tau2); return (l-r)/b/na
    v=val(sig,E)
    for _ in range(250):
        s2=sig.copy(); E2=E.copy(); i=rng.integers(n)
        if i in A:
            s2[i]=np.clip(s2[i]+.3*rng.normal(),-g,g); k=list(A).index(i); E2[k]+=.4*rng.normal(size=m); E2[k]/=np.linalg.norm(E2[k])
        else: s2[i]=rng.choice([-1,1])*(g+rng.choice([0,0,rng.exponential(.3)]))
        w=val(s2,E2)
        if w>v: sig,E,v=s2,E2,w
    l,r=lhs(sig,t,A,G,E,b,g,tau2,True); ctl=max(ctl,(l-r)/b/na)
    best=max(best,v); viol+=v>1e-9
print('1 static inequality: largest (left-right)/(beta |A|) = %.4f kappa (must be <= 0), violations %d; a wrong bound is exceeded by %.4f (must be > 0)'%(best,viol,ctl))
def zeta(a,t,x=None,y=None):
    nt,n=a.shape; dt=1/nt; w,v=np.linalg.eigh(t); et=(v*np.exp(dt*w))@v.T; O=np.eye(nt*n)
    for i in range(nt):
        Bi=np.exp(-dt*a[i])[:,None]*et; r=(i+1)%nt; O[r*n:(r+1)*n,i*n:(i+1)*n]+= -Bi if r else Bi
    s,l=np.linalg.slogdet(O); l+=0.5*dt*a.sum()
    if x is None: return 2*l
    e=np.zeros(nt*n); e[x]=1.; return 2*l+2*math.log(abs(np.linalg.solve(O,e)[y])+1e-150)
def dyn(nt,amp):
    m=np.arange(1,nt//2); ph=2*np.pi*np.outer(np.arange(nt)/nt,m); c=amp/(2*np.pi*m)
    f=np.cos(ph)@(c*rng.normal(size=m.size))+np.sin(ph)@(c*rng.normal(size=m.size)); return f-f.mean()
worst={2:-9e9,3:-9e9}; bad=nan=N=0
for trial in range(900):
    n=rng.integers(3,7); k=rng.choice([1,4,12]); t0=graph(n,.5); t=k*t0; g=k*rng.choice([1.2,1.5,2.5]); D=g-k; eps=.4*D; tau2=(t**2).sum(1).max(); nt=max(24,int(5*k)); nb=rng.integers(2,4)
    sig=rng.choice([-1,1],n)*(g+rng.choice([0,1],n)*rng.exponential(.5*k,n)); sig[:nb]=rng.uniform(-g,g,nb)*rng.choice([0,1]); V=np.zeros((nt,n))
    for s in range(n):
        V[:,s]=dyn(nt,rng.choice([.3,3,3*k]))
        if s>=nb: V[:,s]*=min(1,eps/np.abs(V[:,s]).max())
    a=sig+V; G=list(range(nb,n)); gg=g-eps; Y=gg*(np.linalg.inv(np.eye(n)-np.abs(t)/gg)-np.eye(n))
    lf=math.log(4)+np.sqrt(sig**2+tau2)+math.sqrt(D*D+tau2)-D+np.abs(V).mean(0)+2*eps*tau2/(D-eps)**2
    z=lambda S,ins=False: 0. if not S else (zeta(a[:,S],t[np.ix_(S,S)],0,1) if ins else zeta(a[:,S],t[np.ix_(S,S)]))
    lG=z(G); k2=z([0,1]+G,True)-lG; b2=lf[0]+lf[1]+math.log(4*Y[0,1]+1e-300); r=k2-b2
    N+=1; nan+=not math.isfinite(r); bad+=r>0; worst[2]=max(worst[2],r)
    if nb==3:
        w=4*Y; b3=lf[:3].sum()+math.log(w[0,1]*w[1,2]+w[0,1]*w[0,2]+w[0,2]*w[1,2]+1e-300); c=lambda l: math.exp(min(l-lG-b3,600))
        r=math.log(abs(c(z([0,1,2]+G,True))-c(k2+z([2]+G)))+1e-300); N+=1; nan+=not math.isfinite(r); bad+=r>0; worst[3]=max(worst[3],r)
print('2 amplitudes: cases %d violations %d not finite %d; largest ln(|K|/bound) n=2 %.2f n=3 %.2f'%(N,bad,nan,worst[2],worst[3]))
b3=0
for om in (.05,.2,.5,1.,2.):       # omega = theta sqrt(u); limit field (largest variance): bridge spectrum var = om^2/(2 pi n)^2
    X=np.array([dyn(256,om*math.sqrt(2)) for _ in range(4000)]); Eint=np.exp(np.abs(X).mean(1)).mean(); S=np.abs(X).max(1)
    b3+= Eint>2*math.exp(om*om/24)
    for q in (1.6,1.9,2.2): b3+= (S>q*om).mean()>math.exp(-6*(q-math.sqrt(math.pi/2))**2)+.01
print('3 dynamic part at one site: violations',b3)
n=v=0; mx=0
for u in (.1,.5,2,8,30,100,400):
  for c in (0,.3*math.sqrt(u),.5*u,2*u,5+u):
    for G in np.array([.05,.2,.4,.6,.9,1.2,2])*(u+1):
      for b in (0,.3*G,.7*G,1.5*G):
        if not (G<u+c and (G-c)*math.sqrt(G*G+b*b)<=u*G): continue
        y=np.linspace(-G,G,40001); f=np.sqrt(y*y+b*b)-(y+c)**2/(2*u); m=f.max()
        lnN=np.logaddexp(math.log(2),math.log(2)+u/2+np.logaddexp(c,-c)-math.log(2))
        L=m+math.log(np.trapezoid(np.exp(f-m),y)/math.sqrt(2*math.pi*u))-lnN
        R=math.log(2*G/math.sqrt(2*math.pi*u))-((u+c-G)**2/(2*u)+G-math.sqrt(G*G+b*b))
        L2=None; n+=1; v+=L>R+1e-9; mx=max(mx,math.exp(L-R))
print('4 static part at one site by quadrature: cases',n,'violations',v,'largest ratio %.3f'%mx)
print('RESULT test_linear:','PASS' if viol==0 and ctl>0 and bad==0 and nan==0 and b3==0 and v==0 and n>200 else 'FAIL')
