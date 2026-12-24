# Program one. Floating point (numpy only, below 100 MB, about ten seconds). Units hbar = k_B = 1 unless SI is written.
#  1  constants W_3, J_3, J_2 from the heat kernel          2  one anharmonic atom between two walls (box L = 0, d = 1), basis: sine functions on a grid
#  3  controls: false inequalities that must be detected    4  infinite harmonic chain against the bounds for d = 1; light cone in d = 1, 2
#  5  harmonic crystals: |S(t)| for the figure, line weight of finite plane boxes           6  table for the iron-like example
import math, resource, sys
import numpy as np
bad=0; tests=0
def check(name,ok,info=''):
    global bad,tests; tests+=1
    if not ok: bad+=1; print('CHECK FAILED',name,info)

# ---- 1. p(u) = average of exp(-2u(1-cos theta)); averages of e^{-a} over the torus are integrals of p(u)^d u^{a-1} / Gamma(a)
th=(np.arange(3000)+.5)*np.pi/3000; ct=2*(1-np.cos(th))
def heat(u):
    return np.array([np.mean(np.exp(-x*ct)) if x<1500 else (1+1/(16*x)+9/(512*x*x))/math.sqrt(4*math.pi*x) for x in u])
v=np.linspace(-34,34,2721); hv=v[1]-v[0]; u=np.exp(v); P=heat(u)
W3=float((P**3*u).sum()*hv); J3=float((P**3*u**.5).sum()*hv/math.sqrt(math.pi)); J2=float((P**2*u**.5).sum()*hv/math.sqrt(math.pi))
print('CONST W3=%.6f J3=%.5f J2=%.5f'%(W3,J3,J2))

# ---- 2. one atom: H = p^2/2M + V(q) + V(-q); here D = 2, so the harmonic comparison has the spring constant 2m
def levels(V,M,X=13.,N=330,keep=170):
    x=np.linspace(-X,X,N+2)[1:-1]; h=x[1]-x[0]; i=np.arange(N); d=i[:,None]-i[None,:]
    K=np.where(d==0,math.pi**2/3,2.*(-1.)**d/np.where(d==0,1,d)**2)/(2*M*h*h)
    E,U=np.linalg.eigh(K+np.diag(V(x)+V(-x))); return x,E[:keep]-E[0],U[:,:keep]
def var_h(s,M,b): w=math.sqrt(2*s/M); return 1/math.tanh(b*w/2)/(2*M*w)
low=dict(var=9.,weight=9.,cos=9.,mix=9.,static=9.,window=9.,upper=9.,mean=9.,negative=9.); control=[]
def atom(name,V,M,m,K,b,ks,convex,mix):
    x,E,U=levels(V,M); p=np.exp(-b*E); p/=p.sum(); s2=var_h(m,M,b)
    q=U.T@(x[:,None]*U); v1=float(p@np.diag(q@q)-(p@np.diag(q))**2)
    if convex: low['var']=min(low['var'],s2-v1)
    if name=='harmonic': control.append(('variance bound with 0.9 sigma^2',0.9*s2-v1))
    om=E[:,None]-E[None,:]; z=np.abs(om)<1e-11
    for k in ks:
        A=U.T@(np.exp(1j*k*x)[:,None]*U); a2=abs(p@np.diag(A))**2; W=np.abs(A)**2*p[None,:]; w0=float(W[z].sum())
        low['weight']=min(low['weight'],w0-a2)
        low['negative']=min(low['negative'],1/(math.e*b)-(W*np.maximum(-om,0)).sum())
        if k<3.1: low['mean']=min(low['mean'],-abs((W*om).sum()-k*k/(2*M)))
        if mix: low['mix']=min(low['mix'],a2-math.exp(-k*k*s2))
        if not convex: continue
        if k*math.sqrt(s2)<math.pi/2: low['cos']=min(low['cos'],a2-math.cos(k*math.sqrt(s2))**2)
        F=np.abs(A)**2*np.where(z,b*p[None,:],(p[None,:]-p[:,None])/np.where(z,1,om)); d2=float(F.sum())          # Duhamel norm squared of A
        low['static']=min(low['static'],k*k/(2*m*b)-(d2/b-a2))
        if name=='harmonic' and k<.4: control.append(('Duhamel bound with 0.9/m',0.9*k*k/(2*m*b)-(d2/b-a2)))
        if K:
            low['upper']=min(low['upper'],1-k*k*var_h(K,M,b)+k**4*s2**2/2-a2)
            for e in (1e-9,.03,.1,.3,1.,3.):
                g=max(0.,k*math.sqrt(a2)-e*math.sqrt(b*M))**2/(2*K); low['window']=min(low['window'],k*k/(2*m)-g-(float(F[np.abs(om)<=e].sum())-b*a2))
ks=np.linspace(.15,7.5,50)
for b in (.4,1.,4.,15.):
    for M in (.6,2.):
        atom('quartic',lambda x:.5*x*x+.4*x**4,M,1.,None,b,ks,True,False)
        atom('exponential',lambda x:.5*x*x+.15*np.exp(x)-.15*x,M,1.,None,b,ks,True,False)
        atom('cosine',lambda x:.75*x*x+.5*np.cos(x),M,1.,2.,b,ks,True,False)
        atom('root',lambda x:.5*x*x+1.5*np.sqrt(1+x*x),M,1.,2.5,b,ks,True,True)
        atom('well',lambda x:.125*x*x+2*(1-np.exp(-x*x)),M,.25,None,b,ks,False,True)
        atom('harmonic',lambda x:.5*x*x,M,1.,1.,b,ks,True,True)
print('ONE-ATOM smallest margins:',' '.join('%s=%.2e'%(a,c) for a,c in low.items()))
for a,c in low.items(): check('one atom '+a,-1e-7<c<9,c)

x,E,U=levels(lambda x:.25*x*x+.5*x**4,1.); r=U[:,0]**2; kk=np.linspace(.1,12,4000); f=np.array([r@np.cos(a*x) for a in kk]); i=int(np.argmax(f<0))
print('ZERO ground state in q^2/2 + q^4: first zero of <exp(ikq)> at k sigma = %.2f'%(kk[i]*math.sqrt(.5))); check('zero',i>0)

# ---- 3. controls
for n in ('variance bound with 0.9 sigma^2','Duhamel bound with 0.9/m'):
    t=min(c for a,c in control if a==n); print('CONTROL %s: smallest margin %.3e (must be negative)'%(n,t)); check('control '+n,t<-1e-4,t)

# ---- 4. infinite harmonic chain, spring K, mass M: |S(t)| = exp(-k^2 G(t))
t0=(np.arange(20000)+.5)*np.pi/20000; w0=1/20000; r1=r2=0.
for K in (.5,2.):
    for M in (1.,3.):
        w=2*math.sqrt(K/M)*np.sin(t0/2); c=math.sqrt(K/M); c0=math.sqrt(4*K/M)
        for b in (.2,1.,5.):
            for t in np.geomspace(.5,250,22):
                G=float((w0*(1-np.cos(w*t))/np.tanh(b*w/2)/(2*M*w)).sum()); r=math.ceil(math.e*c0*t)
                for k in (.5,1.,2.,5.): r1=max(r1,math.exp(-k*k*G)/(math.sqrt(b*M*(2*r+1))/(k*t)+4.**-r/6))
        for tau in np.geomspace(math.e**3/c,1e3/c,8):
            G=float((w0*(1-np.exp(-w*tau))/(2*M*w)).sum())
            for k in (.3,1.,2.): r2=max(r2,math.exp(-k*k*G)/(math.sqrt(14*math.sqrt(K*M)/math.log(c*tau))/k))
print('CHAIN largest ratio to the bound: T>0 %.3f, T=0 %.3f'%(r1,r2)); check('chain',r1<=1 and r2<=1)
def modes(L):                                            # box of 2L+1 sites per direction, walls outside; only modes that are not zero at the centre
    N=2*L+2; j=np.arange(1,N,2); return 2-2*np.cos(math.pi*j/N),np.full(len(j),2./N)
def cone(d,L,r,t):                                       # sum over the block |x|_1 <= r of (sin(wt)/w)(x,0)
    N=2*L+2; x=np.arange(1,N); U=math.sqrt(2/N)*np.sin(math.pi*np.outer(x,x)/N); l=2-2*np.cos(math.pi*x/N); a=np.abs(x-L-1)
    if d==1: s=np.sqrt(l); return float(((U*(np.sin(s*t)/s))@U[L])[a<=r].sum())
    s=np.sqrt(np.add.outer(l,l)); B=U@(np.outer(U[L],U[L])*np.sin(s*t)/s)@U.T; return float(B[np.add.outer(a,a)<=r].sum())
q=0.
for d,L in ((1,40),(2,14)):
    for r in range(1,L):
        for t in (.3,.7,1.2,2.):
            z=2*math.sqrt(d)*t; dl=.5*sum(math.exp(2*n*math.log(z)-math.lgamma(2*n+1)) for n in range(r+1,r+90)); e=abs(cone(d,L,r,t)-t)
            check('light cone',e<=t*dl+1e-10,(d,r,t)); q=max(q,e/(t*dl)) if dl>1e-9 else q
print('CONE largest ratio to the bound: %.3f'%q)

# ---- 5. harmonic crystal, m = M = k = 1
def Gmodes(d,L):
    l,w=modes(L); E,Wt=l,w
    for _ in range(d-1): E=np.add.outer(E,l).ravel(); Wt=np.multiply.outer(Wt,w).ravel()
    return np.sqrt(E),Wt
times=[.3,.5,.7,.85,1,1.2,1.4,1.6,1.8,2,2.2,2.5,2.8,3.1,3.5,3.9,4.3,4.8,5.3,5.8,6.5,7.2,8,9,10,11,12.5,14,16,18,20,23,26,30,35,40,46,53,60,70,80,90,100]
for T in (0.,.7):
    for d,L in ((1,1500),(2,150),(3,52)):
        o,w=Gmodes(d,L); c=(1/np.tanh(o/(2*T)) if T else 1.)*w/(2*o)
        S=[math.exp(-float(c@(1-np.cos(o*t)))) for t in times]
        print('FIG T=%.1f d=%d '%(T,d)+' '.join('%g:%.4f'%z for z in zip(times,S))+'  STATIC %.4f'%math.exp(-float(c.sum())))
        del o,w,c
print('PLANE-BOX T=0.7 '+' '.join('L=%d:%.3f'%(L,math.exp(-float((w/(2*o)/np.tanh(o/1.4)).sum()))) for L in (5,20,80,320) for o,w in [Gmodes(2,L)]))

# ---- 6. iron-like example in SI units: sigma^2 = (hbar/M) * integral dt p(m t/M ...)^3 theta(t), theta(t) = (4 pi t)^{-1/2} sum_n exp(-(beta n)^2/4t)
hb,kB,c_,eV,amu=1.054571817e-34,1.380649e-23,2.99792458e8,1.602176634e-19,1.66053906660e-27; M=56.9354*amu; m=33.; kk=14412.5*eV/(hb*c_); w1=math.sqrt(m/M)
def sig2(T):                                             # time in units 1/w1
    th=np.ones(len(u))/np.sqrt(4*np.pi*u)
    if T:
        b=hb*w1/(kB*T); a=b*b/(4*u); small=a<.05          # for many windings use the dual sum
        n=np.arange(1,60)[:,None]; th=np.where(small,(1+2*np.exp(-u*(2*np.pi*n/b)**2).sum(0))/b,th*(1+2*np.exp(-a*n*n).sum(0)))
    return hb/(M*w1)*float((P**3*th*u).sum()*hv)
print('IRON k=%.4e 1/m  recoil energy of a free nucleus %.3f meV'%(kk,1e3*(14412.5**2)/(2*M*c_**2/eV)))
for T in (0,100,300,600):
    s=kk*math.sqrt(sig2(T)); f=kk*math.sqrt(hb*J3/(2*math.sqrt(m*M))+kB*T*W3/m)
    print('IRON T=%d ksigma=%.4f cos2=%.4f gauss=%.4f | explicit bound ksigma=%.4f cos2=%.4f'%(T,s,math.cos(s)**2,math.exp(-s*s),f,math.cos(f)**2))
print('tests',tests,'peak memory MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(10**6 if sys.platform=='darwin' else 1000))
print('RESULT','PASS' if not bad else 'FAIL','failures',bad); sys.exit(bool(bad))
