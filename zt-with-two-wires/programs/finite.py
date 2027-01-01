"""Finite temperature differences. A network of straight wires, each with constant S, conductance g, heat conductance K, solved exactly
(Joule heat, Peltier heat, heat conduction; energy is conserved to rounding). Tests the exact forms (Theorems 1 and 2); controls must fail."""
import numpy as np, resource
rng=np.random.default_rng(7)
def newton(n,E,g,S,K,Th,Tc,src):
    """node 0 is held at Th, node n-1 at Tc; src = electric current pushed into each node; returns V, T, heat into the body at each node"""
    i,j=E.T; V=np.zeros(n); T=np.linspace(Th,Tc,n)
    def F(V,T):
        dT=T[i]-T[j]; J=g*(V[i]-V[j]+S*dT); q=K*dT; w=J*J/g/2; c=np.zeros(n,V.dtype); H=np.zeros(n,V.dtype)
        np.add.at(c,i,J); np.add.at(c,j,-J); np.add.at(H,i,S*T[i]*J+q-w); np.add.at(H,j,-(S*T[j]*J+q+w)); return c-src,H
    for it in range(60):
        c,H=F(V,T); r=np.r_[c[:-1],H[1:-1]]; M=np.zeros((2*n-3,2*n-3)); e=1e-30
        for k in range(n-1): v=V.astype(complex); v[k]+=1j*e; a,b=F(v,T.astype(complex)); M[:,k]=np.r_[a[:-1],b[1:-1]].imag/e
        for k in range(1,n-1): t=T.astype(complex); t[k]+=1j*e; a,b=F(V.astype(complex),t); M[:,n-2+k]=np.r_[a[:-1],b[1:-1]].imag/e
        d=np.linalg.solve(M,-r); s=min(1,.3*Tc/max(1e-300,abs(d[n-1:]).max())); V[:-1]+=s*d[:n-1]; T[1:-1]+=s*d[n-1:]
        if T.min()<=0: return None
        if s==1 and abs(d).max()<1e-9*Th: return V,T,F(V,T)[1]
    return None
def local(E,g,S,K,V,T):
    """largest local zT and largest temperature, also inside the wires (parabolic profile)"""
    i,j=E.T; J=g*(V[i]-V[j]+S*(T[i]-T[j])); q=J*J/g/K+1e-300; x=.5+(T[j]-T[i])/q; t=np.maximum(T[i],T[j]); inn=(x>0)&(x<1); y=np.where(inn,x,0)
    t=np.where(inn,T[i]+(T[j]-T[i])*y+q/2*y*(1-y),t); z=S*S*g/K*t; return z.max(),t.max(),np.average(z,weights=K)
def fast(n,E,g,a,b):
    L=np.zeros((n,n)); i,j=E.T; np.add.at(L,(i,i),g); np.add.at(L,(j,j),g); np.add.at(L,(i,j),-g); np.add.at(L,(j,i),-g); x=np.zeros(n); r=np.zeros(n); r[a]+=1; r[b]-=1; x[1:]=np.linalg.solve(L[1:,1:],r[1:]); return x[a]-x[b]
red=lambda z:(np.sqrt(1+z)-1)/(np.sqrt(1+z)+1)
def test(n,E,g,S,K,Th,Tc,a,b,load=(.5,)):
    o=newton(n,E,g,S,K,Th,Tc,np.zeros(n))
    if o is None: return None
    V,T,H=o; zm,tm,_=local(E,g,S,K,V,T); R=fast(n,E,g,a,b); v=V[a]-V[b]; en=abs(H.sum())/H[0]
    top=(tm-Th)/(Th-Tc); r1=v*v/(R*tm*H[0]*(1/Tc-1/Th)*zm); rh=r1*tm/Th; r2=-9; rm=-9
    for l in load:
        I=l*v/R; s=np.zeros(n); s[a]-=I; s[b]+=I; o=newton(n,E,g,S,K,Th,Tc,s)
        if o is None: continue
        V,T,H=o; W=I*(V[a]-V[b]); zm,_,za=local(E,g,S,K,V,T); en=max(en,abs(H.sum()-W)/H[0])
        if H[0]>0 and H[-1]<0:
            x=np.log(-H[0]/H[-1])/np.log(Th/Tc)
            if x/red(zm)>r2: r2=x/red(zm); rm=x/red(za)
    return r1,rh,r2,rm,en,top
def draw(n,k):
    E=[(p,p+1) for p in range(n-1)]+[tuple(rng.choice(n,2,False)) for _ in range(n)]; E=np.array(E); m=len(E); z=rng.uniform(0,3,m); g=10**rng.uniform(-k,k,m); K=10**rng.uniform(-k,k,m); return E,g,rng.choice([-1,1],m)*np.sqrt(z*K/g),K
M=np.full(5,-9.); done=0; hot=[0,0.]
for r in range(500):
    n=int(rng.integers(3,11)); E,g,S,K=draw(n,rng.choice([.3,1])); Th=rng.uniform(1.05,2.5)
    a,b=(0,n-1) if r%2 else rng.choice(n,2,False); o=test(n,E,g,S,K,Th,1.,a,b,(.3,.5,.7))
    if o: M=np.maximum(M,o[:5]); done+=1; hot=[hot[0]+(o[5]>1e-9),max(hot[1],o[5])]
print('networks solved',done,'of 500; energy balance error %.1e'%M[4])
print('  Theorem 1 exact form, largest ratio %.4f ; with Th instead of the largest temperature %.4f'%(M[0],M[1])); print('  Theorem 2, largest ratio %.4f ; control with the MEAN local zT %.4f'%(M[2],M[3]))
print('  networks with a place hotter than the heater: %d, largest (T_max-T_h)/(T_h-T_c) %.4f'%tuple(hot))
def pump(n,d):
    """n fat pairs in series between heater (node 0) and sink, closed on one more pair based at the heater; its free end is node 1"""
    w=[]; H=[2+i for i in range(n+1)]; C=[3+n+i for i in range(n)]; last=3+2*n
    for h in H: w.append((0,h,1e-9,0.,1e5))
    for c in C: w.append((c,last,1e-9,0.,1e5))
    for i in range(n): w+=[(H[i],C[i],100.,1.,1.),(C[i],H[i+1],100.,-1.,1.)]
    w+=[(H[n],1,1.,1.,1.),(1,H[0],1.,-1.,1.)]; w=np.array(w); o=newton(last+1,w[:,:2].astype(int),*w[:,2:].T,1+d,1.,np.zeros(last+1)); zp=4/(2*(2+2*n/100)); return (o[1][1]-1-d)/d,n*zp/(1+zp)
pu=[pump(n,1e-3) for n in (1,4)]; print('  built-in heat pump, (T_free - T_h)/dT: 1 pair %.4f (formula %.4f), 4 pairs %.4f (formula %.4f)'%(*pu[0],*pu[1]))
asc=[0]*4                                                                               # ascent against both theorems
for w in (0,2):
    for con in ((0,5),(1,4)):
        n=6; E,g,S,K=draw(n,.3); p=np.array([np.log(g),S,np.log(K)]); f=lambda p:(lambda o:(-9 if o is None else o[w]))(test(n,E,np.exp(p[0]),p[1],np.exp(p[2]),2.,1.,*con,(.45,))); c=f(p)
        for it in range(500):
            q=p+rng.normal(0,.3,p.shape)*(rng.random(p.shape)<.3); v=f(q)
            if v>c: p,c=q,v
        asc[con[0]+w]=c
print('  ascent, Th = 2 Tc: Theorem 1 %.4f (same contacts) %.4f (four different contacts); Theorem 2 %.4f, %.4f'%tuple(asc))
N=60; E=np.array([(p,p+1) for p in range(N)]); K=np.ones(N); z=1.; Tm=np.linspace(2,1,N+1); Tm=(Tm[1:]+Tm[:-1])/2; u=np.sqrt(1+z)-1   # the best possible graded leg
for it in range(6):
    S=1/Tm; g=z*K/(S*S*Tm); I=u/N; c=None
    for l in np.linspace(.9,1.5,13):
        s=np.zeros(N+1); s[0]+=l*I; s[N]-=l*I; V,T,H=newton(N+1,E,g,S,K,2.,1.,s); x=np.log(-H[0]/H[-1])/np.log(2)/red(local(E,g,S,K,V,T)[0])
        if c is None or x>c[0]: c=(x,T,1+H[-1]/H[0])
    Tm=(c[1][1:]+c[1][:-1])/2
print('  graded leg with local zT = 1, Th = 2 Tc: efficiency %.4f, limit %.4f, ratio of logarithms %.4f'%(c[2],1-.5**red(1.),c[0]))
ok=M[0]<=1+1e-8 and M[2]<=1+1e-8 and max(asc)<=1+1e-8 and M[4]<1e-8 and c[0]>.98 and all(abs(a-b)<.02*b for a,b in pu) and c[0]<=1+1e-8; bad=M[3]>1
print('control above 1 as it must be:',bad,' peak MB %d'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print('finite.py','PASSED' if ok and bad else 'FAILED')
