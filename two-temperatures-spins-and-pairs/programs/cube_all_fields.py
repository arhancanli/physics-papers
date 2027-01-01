# Holes = hard-core bosons in a static Z2 field u at T > 0: all 32 classes of fields of a cube. Second program for the lemmas behind Theorems 2, 3, 5 and Proposition 6. Floating point.
import numpy as np, itertools
def graph(name):
    if name=='cube':
        S=list(itertools.product((0,1),repeat=3)); ix={s:i for i,s in enumerate(S)}
        E=[(ix[s],ix[tuple(s[k]+(k==j) for k in range(3))]) for s in S for j in range(3) if s[j]==0]
        F=[]
        for j,k in ((0,1),(0,2),(1,2)):
            for c in (0,1):
                f=[]
                for a,b in ((0,0),(1,0),(1,1),(0,1)):
                    q=[0]*3; q[j]=a; q[k]=b; q[3-j-k]=c; f.append(ix[tuple(q)])
                F.append(f)
        return 8,E,F,3
def classes(n,E):
    par=list(range(n)); free=[]
    def f(a):
        while par[a]!=a: a=par[a]
        return a
    for i,(a,b) in enumerate(E):
        if f(a)!=f(b): par[f(a)]=f(b)
        else: free.append(i)
    for c in itertools.product((1,-1),repeat=len(free)):
        u=np.ones(len(E)); u[free]=c; yield u
def setup(name):
    n,E,F,deg=graph(name); D=1<<n; B=[]
    for x in range(n):
        m=np.zeros((D,D))
        for s in range(D):
            if s>>x&1: m[s^(1<<x),s]=1
        B.append(m)
    N=np.array([bin(s).count('1') for s in range(D)]); hop=[B[a].T@B[b]+B[b].T@B[a] for a,b in E]; out=[]
    for u in classes(n,E):
        d={E[i]:u[i] for i in range(len(E))}; g=lambda a,b: d.get((a,b),d.get((b,a)))
        fl=sum(g(f[0],f[1])*g(f[1],f[2])*g(f[2],f[3])*g(f[3],f[0])<0 for f in F)
        out.append((u,fl)+tuple(np.linalg.eigh(-sum(u[i]*hop[i] for i in range(len(E))))))
    return n,E,deg,B,N,hop,out
def fun(A,f):
    w,Q=np.linalg.eigh(A); return (Q*f(w))@Q.T
bad=0
def say(name,ok,info=''):
    global bad; bad+=(not ok); print(('ok   ' if ok else 'FAIL ')+name,info)
n,E,deg,B,N,hop,out=setup('cube'); A=np.zeros((n,n))
for a,b in E: A[a,b]=A[b,a]=1
m1=m2=m3=mp=dia=9; m4=[9,9]; c1=c2=c3=c4=c5=cnt=0; off=~np.eye(n,dtype=bool); sg=(-1.)**N
for beta in (.1,.3,1.,2.5):
    for z in (.02,.1,.4,1.):
        zN=z**N; zeta=z/(1+z); top=np.exp(deg*beta); S=fun(A,lambda w:zeta*np.exp(beta*w)/(1-zeta*np.exp(beta*w))) if zeta*top<1 else None
        S1=zeta*fun(A,lambda w:np.exp(beta*w)); S2=fun(A,lambda w:zeta**2*np.exp(beta*w)/(1-zeta**2*np.exp(beta*w))) if zeta*top<1 else None
        eta=-np.log((1-zeta*top)*(1-zeta/top)/(1-zeta)**2)/(2*deg) if zeta*top<1 else None; Z1=None
        for (u,fl,w,Q) in out:
            Mz=((Q*np.exp(-beta*w))@Q.T)*zN[:,None]; Z=np.trace(Mz); Z1=Z if Z1 is None else Z1
            dia=min(dia,Z1/Z-1); G=np.array([[np.sum((B[x].T@B[y])*Mz.T) for y in range(n)] for x in range(n)])/Z; cnt+=1
            ww,QQ=np.linalg.eigh(-sum(u[i]*hop[i] for i in range(len(E)) if 3 not in E[i])); Zi=np.sum(((QQ**2)@np.exp(-beta*ww))*zN)
            m1=min(m1,Z/Zi-1); c1+=(Z<1.02*Zi)          # Zi = (1+z) Z(G minus vertex 3)
            if S is not None:
                m2=min(m2,(S-abs(G))[off].min()); c2+=(abs(G)>S1+1e-12)[off].any(); c5+=(abs(G)>S2+1e-12)[off].any()
                Zp=(Z**2+np.sum(np.diag(Mz)*sg)**2)/2
                for x in range(n):
                    for y in range(x):
                        o=B[x]@B[y].T; mp=min(mp,(1+z)/z*S[x,y]**2-(np.sum(o*Mz.T)**2+np.sum(o*(Mz*sg[:,None]).T)**2)/2/Zp)
                r=np.log(Z)/n-np.log(1+z); m4=[min(m4[0],r),min(m4[1],eta-r)]; c4+=(r>eta/2+1e-12)
            if fl==0:
                Qq=z*fun(A,lambda w:np.exp(beta*w))[0,0]; m3=min(m3,G[0,0]-Qq/(1+Qq*(1+2*deg*beta))); c3+=(G[0,0]<Qq)
print('cube: 32 fields x 16 (beta,z) =',cnt,'cases')
say('removal: Z(G) >= (1+z) Z(G minus x), every field',m1>-1e-12,'smallest ratio - 1 = %.2e'%m1); say(' control: 1.02 (1+z) must fail',c1>0,c1)
say('field-free trace is the largest',dia>-1e-12,'%.1e'%dia)
say('strand bound |G(x,y)| <= sum zeta^k q_k, every field',m2>-1e-12,'smallest slack %.2e'%m2); say(' control: only k = 1 must fail',c2>0,c2); say(' control: zeta squared must fail',c5>0,c5)
say('pair correlation with parity <= (1+z)/z (sum)^2',mp>-1e-12,'%.2e'%mp)
say('density >= Q/(1+Q(1+2 deg beta t)), no flux',m3>-1e-12,'%.2e'%m3); say(' control: density >= Q must fail',c3>0,c3)
say('log Z per site between log(1+z) and log(1+z)+eta',min(m4)>-1e-12,'%.1e %.1e'%tuple(m4)); say(' control: eta/2 must fail',c4>0,c4)
print('failures',bad)
raise SystemExit(bad>0)
