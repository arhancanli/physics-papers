# Floating-point test of Section 2: two spatial sites joined by one link, N_t=4. (a) Average of det(D+m) over random matrices; (b) sum over occupation numbers
# and signed baryon loops; (c) trace of the slice operators. Control: SU(3) without baryon loops must disagree. (d) The limit N_t -> infinity.
import numpy as np, math, sys
from numpy.linalg import matrix_power as mp
rng=np.random.default_rng(11); w=(1,1/3,1/12,1/36); Nt=4
at=lambda c,t:c*Nt+t%Nt
L=[(at(c,t),at(c,t+1),-1 if t==Nt-1 else 1,0) for c in (0,1) for t in range(Nt)]+[(at(0,t),at(1,t),(-1)**t,1) for t in range(Nt)]
def loops():                                                       # all closed oriented self-avoiding loops: sites, sign, number of space hops
    s={}
    for x,y,e,k in L: s[(x,y)]=(e,k); s[(y,x)]=(-e,k)
    nb={}; [nb.setdefault(x,[]).append(y) for x,y in s]; out=[]
    def go(p):
        for y in nb[p[-1]]:
            if y==p[0] and len(p)>2: out.append(tuple(p))
            elif y>p[0] and y not in p: go(p+[y])
    for v in nb: go([v])
    res=[]
    for p in out:
        pr=1; h=0
        for a,b in zip(p,p[1:]+p[:1]): pr*=s[(a,b)][0]; h+=s[(a,b)][1]
        res.append((frozenset(p),-pr,h))
    return res
def mesons(free,kap,m):                                            # occupation numbers on the links inside `free`, the rest of each site is filled by monomers
    ls=[(x,y,k) for x,y,e,k in L if x in free and y in free]; last={}
    for i,(x,y,k) in enumerate(ls): last[x]=i; last[y]=i
    mon=[1.,m,m*m/2,m**3/6]
    def rec(i,occ):
        if i==len(ls): return 1.
        x,y,k=ls[i]; t=0
        for n in range(4):
            if occ[x]+n>3 or occ[y]+n>3: break
            occ[x]+=n; occ[y]+=n; f=w[n]*(kap**n if k else 1)
            for z in (x,y):
                if last[z]==i: f*=6*mon[3-occ[z]]
            if f: t+=f*rec(i+1,occ)
            occ[x]-=n; occ[y]-=n
        return t
    return rec(0,{x:0 for x in free})*(6*mon[3])**sum(x not in last for x in free)
C=loops()
def exact(g,m,su3):
    allv=frozenset(range(2*Nt)); tot=0; cache={}
    def rec(i,used,wt):
        nonlocal tot
        free=allv-used
        if free not in cache: cache[free]=mesons(free,g*g,m) if free else 1.
        tot+=wt*cache[free]
        if su3:
            for j in range(i,len(C)):
                if not (C[j][0]&used): rec(j+1,used|C[j][0],wt*C[j][1]*g**(3*C[j][2]))
    rec(0,frozenset(),1.); return tot
def haar(n,su3):
    z=rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3)); q,r=np.linalg.qr(z); d=np.einsum('nii->ni',r); q=q*(d/abs(d))[:,None,:]
    if su3: q=q*(np.linalg.det(q)**(-1/3))[:,None,None]
    return q
def average(g,m,su3,N=120000,B=4000):                              # g: weight of the space hopping, 1 in time
    v=[]
    for _ in range(N//B):
        D=np.zeros((B,6*Nt,6*Nt),complex); i=np.arange(6*Nt); D[:,i,i]=m
        for x,y,e,k in L:
            U=haar(B,su3)*e*(g if k else 1); D[:,3*x:3*x+3,3*y:3*y+3]=U; D[:,3*y:3*y+3,3*x:3*x+3]=-np.conj(np.swapaxes(U,1,2))
        v.append(np.linalg.det(D).real)
    v=np.concatenate(v); return v.mean(),v.std()/math.sqrt(N)
def slices(kap,m,vac,N):                                           # (V_+ V_-)^(N/2) on two sites
    d=4+vac; S=np.zeros((d,d)); S[1,0]=S[3,2]=3**.5; S[2,1]=2; R=np.zeros((d*d,d*d))
    mono=lambda A,k:sum(m**n/math.factorial(n)*mp(A,k+n) for n in range(4))
    for k in range(4): R+=w[k]*kap**k*np.kron(mono(S,k),mono(S.T,k))
    return np.trace(mp(R@R.T,N//2))
bad=0; print('N_t=4: oriented baryon loops',len(C),', with sign -1:',sum(c[1]<0 for c in C),', without space hop:',sum(c[2]==0 for c in C),'all with sign +1:',all(c[1]>0 for c in C if c[2]==0))
for su3 in (True,False):
    for g,m in ((.0,0.),(.7,0.),(1.,0.),(1.,.6),(1.4,.3)):
        a,e=average(g,m,su3); x=exact(g,m,su3); bad+=abs(a-x)>4*e
        print('SU(3)' if su3 else 'U(3) ','space hopping',g,'mass',m,'average %.5g +- %.2g'%(a,e),'sum %.6g'%x,'deviation %.1f errors'%((a-x)/e),flush=True)
        if not su3: y=slices(g*g,m,0,Nt); bad+=abs(y-x)>1e-9*x; print('      trace of the slice operators %.6g'%y)
a,e=average(0.,0.,True); y=exact(0.,0.,False); print('control: SU(3) without baryon loops %.4g, average %.4g +- %.2g'%(y,a,e),'disagree, as they must' if abs(a-y)>10*e else 'WRONG'); bad+=abs(a-y)<=10*e
T=1.2; h=.5; d=6; S=np.zeros((d,d)); S[1,0]=S[3,2]=3**.5; S[2,1]=2; I=np.eye(d); a=np.kron(S,I); b=np.kron(I,S)
lim=np.exp(np.linalg.eigvalsh((.5*(a@b.T+a.T@b)/3+h*(a+a.T+b+b.T)/2)/T)).sum(); prev=9
for N in (4,16,64,256,1024):
    z=slices(1/(T*N),h/(T*N),2,N); dev=abs(z/lim-1); print('N_t',N,'trace without moving baryons %.6f limit %.6f'%(z,lim))
bad+=dev>1e-4; print('RESULT reduction','PASS' if not bad else 'FAIL'); sys.exit(int(bad>0))
