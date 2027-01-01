# (1) The flux sum with missing faces, step (iii) in the proof of Theorem 2; (2) the inputs of the inequality for n_0 on a ring of 8 sites at half filling. Floating point.
import numpy as np, itertools
bad=0
def say(n,ok,i=''):
    global bad; bad+=(not ok); print(('ok   ' if ok else 'FAIL ')+n,i)
V=list(itertools.product(range(3),range(3),range(2))); ix={v:i for i,v in enumerate(V)}; E=[]
for v in V:
    for j in range(3):
        w=list(v); w[j]+=1
        if tuple(w) in ix: E.append((ix[v],ix[tuple(w)]))
par=list(range(len(V))); ad={i:[] for i in range(len(V))}; tree=set()
def fd(a):
    while par[a]!=a: a=par[a]
    return a
for k,(a,b) in enumerate(E):
    if fd(a)!=fd(b): par[fd(a)]=fd(b); tree.add(k); ad[a].append((b,k)); ad[b].append((a,k))
def path(a,b,seen):
    if a==b: return 0
    for c,k in ad[a]:
        if c not in seen:
            r=path(c,b,seen|{c})
            if r is not None: return r^(1<<k)
basis=[(1<<k)^path(a,b,{a}) for k,(a,b) in enumerate(E) if k not in tree]; fs=np.zeros(1,dtype=np.int64)
for b in basis: fs=np.concatenate([fs,fs^b])
pop=lambda a: np.array([bin(int(q)).count('1') for q in a])
def box(x0,y0,X=1): return sum(1<<k for k,(a,b) in enumerate(E) if all(x0<=V[i][0]<=x0+X and y0<=V[i][1]<=y0+1 for i in (a,b)))
face=sum(1<<k for k,(a,b) in enumerate(E) if all(V[i][0]<=1 and V[i][1]<=1 and V[i][2]==0 for i in (a,b)))
worst=ctl=0                                   # for EACH set h outside M: sum over its completions, M without K term, against the full weight
for name,M in (('one broken vertex (12)',box(0,0)),('two neighbours (20)',box(0,0,2)),('broken edge (4)',face),('vertex + far edge',box(1,1)|face)):
    m=bin(M).count('1'); h,inv=np.unique(fs&~np.int64(M),return_inverse=True); ins=pop(fs&np.int64(M)).astype(float); num=np.bincount(inv)
    for x in (.3,.07,.01,.001):
        full=np.bincount(inv,weights=x**ins); r=(num*x**(m/2)/full).max(); worst=max(worst,r/2**m); ctl=max(ctl,(num/full).max()/2**m)
    print('   ',name,'|M|=%d, %d outside sets, largest smallest completion %d (<= |M|/2)'%(m,len(h),int(np.array([ins[inv==i].min() for i in range(0,len(h),max(1,len(h)//400))]).max())))
say('flux sum with missing faces <= 2^|M| times the full weight, for each outside set',worst<=1,'largest ratio/2^|M| = %.3g'%worst); say(' control: without the factor x^(|M|/2) it must fail',ctl>1,'%.3g'%ctl)
n=8; D=1<<n; s=np.arange(D); flip=lambda x: s^(1<<x); up=lambda x:(s>>x&1)
def S1(x): m=np.zeros((D,D)); m[flip(x),s]=.5; return m
H=np.zeros((D,D))
for x in range(n):
    y=(x+1)%n; w=up(x)!=up(y); H[(s^(1<<x)^(1<<y))[w],s[w]]-=1
w,Q=np.linalg.eigh(H); ok=[9]*5; c1=0
for T in (.2,.5,1.,3.):
    W=np.exp(-(w-w[0])/T); Z=W.sum(); rho=(Q*W/Z)@Q.T; e=np.sum(rho*(S1(0)@S1(1)).T); z=up(0)-.5; z1=up(1)-.5; e3=np.sum(np.diag(rho)*z*z1); gs=0
    ok[3]=min(ok[3],e3+4*e*e)
    for k in range(n):
        p=2*np.pi*k/n; A=sum(np.exp(1j*p*x)*S1(x) for x in range(n))/np.sqrt(n); a=abs(Q.T@A@Q)**2; g=np.sum(a*W)/Z; c=np.cos(p); gs+=g*c/n
        dE=w[:,None]-w[None,:]; d=np.where(abs(dE)<1e-9,W[None,:]/T,(W[None,:]-W[:,None])/np.where(abs(dE)<1e-9,1,dE)); B=np.sum(a*d)/Z; C=np.sum(a*dE*(W[None,:]-W[:,None]))/Z
        ok[1]=min(ok[1],1e-9-abs(C-4*(e-e3*c)))
        if k:
            lim=1/(4*(1-c)); ok[0]=min(ok[0],lim-B); c1+=(B>lim/2)
        ok[2]=min(ok[2],np.sqrt(B*C)+2*T*B-2*g)
    ok[4]=min(ok[4],1e-10-abs(gs-e))
for q,nm in zip(ok,('Duhamel function <= 1/(2t E_p)','double commutator = 4t d (e - e3 c_p), d = 1','2g <= sqrt(BC)+2TB','e3 >= -4 e^2','sum rule')): say(nm,q>-1e-12,'%.2e'%q)
say(' control: half the Duhamel bound must fail',c1>0,c1); print('failures',bad)
raise SystemExit(bad>0)
