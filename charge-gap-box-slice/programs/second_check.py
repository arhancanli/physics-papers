# State (G): ground state with N particles, H - mu N, mu in the middle of the charge gap. Tests (FLOATING POINT):
#  W  Ward identity: G(X,Y) = Phi(s2)-Phi(s1)+sum int t (C_out - C_in)          (must be 0)
#  S  the surface inequality, [G - RHS]/G                                          (must be <= 0)
#  P  product lemma: G(X,Z)G(Z,Y)/((sqrt n+sqrt(1-n))^2 G(X,Y))                    (must be <= 1)
#  K  kappa = smallest (sum over the surface of C sqrt(G G))/sqrt G                (information: how sharp)
#  L  linear version: G/(sum over the surface of G(X,Z)G(Z',Y))                    (information)
# usage: second_check.py SEED TRIALS VMAX(in units of t)
import numpy as np, sys, resource
class Sys:
    def __init__(s,n,bonds,t,V,u,N):
        s.n=n; d=1<<n; cnt=np.array([bin(i).count('1') for i in range(d)])
        H=np.zeros((d,d)); dg=np.zeros(d)
        for i in range(d):
            for (x,y),a,v in zip(bonds,t,V):
                if i>>x&1 and i>>y&1: dg[i]+=v
                if (i>>x&1)!=(i>>y&1): H[i^(1<<x)^(1<<y),i]-=a
            dg[i]+=sum(u[x] for x in range(n) if i>>x&1)
        H[np.arange(d),np.arange(d)]+=dg
        E=np.zeros(d); U=np.zeros((d,d)); g={}
        for m in range(n+1):
            I=np.where(cnt==m)[0]; w,v=np.linalg.eigh(H[np.ix_(I,I)]); E[I]=w; U[np.ix_(I,I)]=v; g[m]=w[0]
            if m==N: k0=I[0]
        s.gap=g[N+1]+g[N-1]-2*g[N]; s.mu=(g[N+1]-g[N-1])/2
        s.A=E-g[N]-s.mu*(cnt-N); s.f=np.zeros(d); s.f[k0]=1
        s.b=[]
        for x in range(n):
            B=np.zeros((d,d)); 
            for i in range(d):
                if i>>x&1: B[i^(1<<x),i]=1
            s.b.append(U.T@B@U)
        s.dens=[float(np.sum((B@s.f)**2)) for B in s.b]
    def T(s,ops):           # ops: (time, order, 'c'/'a', site); larger (time,order) stands on the left
        ops=sorted(ops,key=lambda o:(o[0],o[1])); v=s.f; t0=ops[0][0]
        for o in ops:
            if o[0]>t0: v=np.exp(-np.minimum((o[0]-t0)*s.A,700))*v; t0=o[0]
            v=(s.b[o[3]].T if o[2]=='c' else s.b[o[3]])@v
        return float(s.f@v)
    def G(s,X,Y): return s.T([(X[1],0,'c',X[0]),(Y[1],0,'a',Y[0])])
gl=np.polynomial.legendre.leggauss(7)
def nodes(a,b,cuts):
    c=[a]+sorted(x for x in cuts if a<x<b)+[b]; out=[]
    for p,q in zip(c,c[1:]):
        m=max(1,int(np.ceil((q-p)/.7)))
        for j in range(m):
            l=p+(q-p)*j/m; h=(q-p)/m; out+=[(l+h*(z+1)/2,w*h/2) for z,w in zip(*gl)]
    return out
def surface(S,bonds,t,B,X,Y,s1,s2):
    g=S.G(X,Y); ward=0.; rhs=0.; lin=0.; cl=0.; pr=0.
    sr=lambda z: np.sqrt(max(z,0))
    for s,sg in ((s2,1),(s1,-1)):
        for z in B:
            n=S.dens[z]; Z=(z,s); P=S.G(X,Z)*S.G(Z,Y)
            c=S.T([(X[1],0,'c',X[0]),(Y[1],0,'a',Y[0]),(s,0,'a',z),(s,1,'c',z)])-g*n
            ward+=sg*c; e=(1-n if sg>0 else n); rhs+=2*sr(g*e*P)-P; lin+=P; cl+=2*sr(e*P)
            pr=max(pr,P/g/(sr(n)+sr(1-n))**2)
    for (x,y),a in zip(bonds,t):
        if (x in B)==(y in B): continue
        z,w=(x,y) if x in B else (y,x); k=S.G((w,0),(z,0))
        for s,wt in nodes(s1,s2,(X[1],Y[1])):
            Xo=[(X[1],0,'c',X[0]),(Y[1],0,'a',Y[0])]
            out=S.T(Xo+[(s,0,'c',w),(s,0,'a',z)])-g*k; inn=S.T(Xo+[(s,0,'c',z),(s,0,'a',w)])-g*k
            P=S.G(X,(z,s))*S.G((w,s),Y); Q=S.G(X,(w,s))*S.G((z,s),Y)
            ward+=wt*a*(out-inn); rhs+=wt*a*(P+2*sr(g*k*P)+2*sr(g*k*Q)-Q); lin+=wt*a*(P+Q); cl+=wt*a*((2*sr(k)+2/sr(k))*sr(P)+2*sr(k)*sr(Q))
    return g,abs(ward-g)/g,(g-rhs)/g,pr,cl/sr(g),g/lin
def graph(r,n):
    b=set()
    for i in range(1,n): b.add((int(r.integers(i)),i))
    for _ in range(int(r.integers(0,n+1))):
        x,y=sorted(r.choice(n,2,replace=False).tolist()); b.add((x,y))
    return sorted(b)
if __name__=="__main__":
    seed,tr,vm=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); r=np.random.default_rng(seed); R=[]
    for q in range(tr):
        n=int(r.integers(3,8)); b=graph(r,n); t=r.uniform(.05,1.5,len(b)); V=vm*t*(np.ones(len(b)) if r.random()<.5 else r.uniform(-1,1,len(b)))
        u=r.uniform(-1,1,n)*r.choice([0,1,5]); N=int(r.integers(1,n)); S=Sys(n,b,t,V,u,N)
        for _ in range(3):
            B=[int(x) for x in r.choice(n,int(r.integers(1,n)),replace=False)]; X=(B[0],0.)
            s1,s2=-r.uniform(.1,2.5),r.uniform(.1,2.5); y=int(r.integers(n))
            tY=float(r.uniform(-4,4)) if y not in B else float(r.choice([s1-r.uniform(.05,2),s2+r.uniform(.05,2)]))
            o=surface(S,b,t,B,X,(y,tY),s1,s2)
            if o[0]>1e-9: R.append(o[1:]+(o[0],n,V.max()/t.max(),S.gap))
    R=np.array(R); print("VMAX",vm,"cases",len(R),"| Ward err max %.1e"%R[:,0].max(),"| S max %.3f viol %d"%(R[:,1].max(),(R[:,1]>1e-9).sum()),"| P max %.4f viol %d"%(R[:,2].max(),(R[:,2]>1+1e-9).sum()),"| clean form: min sum/sqrtG %.3f"%R[:,3].min(),"| linear: max G/sum %.2f, 99%% %.2f"%(R[:,4].max(),np.quantile(R[:,4],.99)),"| smallest G %.1e min gap %.1e"%(R[:,5].min(),R[:,8].min()),"| peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
