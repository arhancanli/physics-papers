"""Random bodies in three dimensions, small temperature differences (linear response).
Every bond has its own conductance g, Seebeck coefficient S (both signs), heat conductance K. Mean temperature T = 1.
Tests Theorem 1 and Theorem 3; two controls must fail."""
import numpy as np, itertools, resource
rng=np.random.default_rng(3)
n=4; idx={p:i for i,p in enumerate(itertools.product(range(n),repeat=3))}; N=n**3
E=[(idx[p],idx[q]) for p in idx for d in range(3) for q in [tuple(p[k]+(k==d) for k in range(3))] if q in idx]
E=np.array(E); m=len(E); D=np.zeros((m,N)); D[range(m),E[:,0]]=1; D[range(m),E[:,1]]=-1
def lap(w): return D.T@(w[:,None]*D)
def solve(A,b,ground):
    k=[i for i in range(len(b)) if i not in ground]; x=np.zeros(len(b),complex if np.iscomplexobj(A) else float); x[k]=np.linalg.solve(A[np.ix_(k,k)],b[k]); return x
def readings(g,S,K,h,c,a,b,w=None,C=None,cap=None):
    """zT2, Harman value, usual four-probe value and the resistances"""
    G=lap(g); M=lap(g*S); H=lap(g*S*S+K); A=np.block([[G,M],[M,H]]); e=np.eye(2*N)
    u=solve(A,e[N+h]-e[N+c],[0,N+c]); dT=u[N+h]-u[N+c]; X=u[a]-u[b]                 # heat flow 1, no current
    f=solve(G,e[a,:N]-e[b,:N],[0]); Rac=f[a]-f[b]                                       # fast resistance
    v=solve(A,e[a]-e[b],[0,N+c]); R2=v[a]-v[b]                                          # slow, contacts h and c insulated
    i=solve(A,e[a]-e[b],[0,N+c,N+h]); Ris=i[a]-i[b]                                     # slow, h and c held at one temperature
    o=dict(z2=X*X/(dT*Rac),za=X*X/(dT*R2),har=R2/Rac-1,Rac=Rac,R2=R2,Ris=Ris)
    if w is not None:
        B=A.astype(complex); B[N:,N:]+=1j*w*np.diag(C); o['Zth']=(lambda q:(q[a]-q[b]).real)(solve(B,(e[a]-e[b]).astype(complex),[0]))
        g2=g+1j*w*cap; G=lap(g2); q=solve(G,(e[a,:N]-e[b,:N]).astype(complex),[0]); o['Zel']=(q[a]-q[b]).real
    # usual way: heat and current from h to c, voltage and temperature probes at a and b; per equal geometry factor
    k=solve(G if w is None else lap(g),e[h,:N]-e[c,:N],[0]); r4=abs(k[a]-k[b]); t4=abs(u[N+a]-u[N+b]); s4=X/(u[N+a]-u[N+b]) if t4>0 else 0
    o['four']=s4*s4*t4/r4 if r4>0 else 0
    return o
mx=dict.fromkeys(['z2/zmax','Harman/zmax','(z2 with slow R)(1+1/zmax)','Rac/R isothermal','Rac/Re Z(frequency)','Re Z(frequency)/R2','four-probe/zmax','z2 with shorted seams/zmax'],0.)
def one(g,S,K,con):
    zm=(S*S*g/K).max(); w=10**rng.uniform(-3,3); cap=np.where(g<np.median(g),1.,0.)
    o=readings(g,S,K,*con,w=w,C=10**rng.uniform(-1,1,N),cap=cap)
    v=[o['z2']/zm,o['har']/zm,o['za']*(1+1/zm),o['Rac']/o['Ris'],o['Rac']/o['Zth'],o['Zth']/o['R2'],o['four']/zm,o['z2']*o['Rac']/o['Zel']/zm]
    for q,x in zip(mx,v): mx[q]=max(mx[q],x)
    return v[0]
def draw(k):
    nm=rng.integers(1,6); t=rng.integers(0,nm,m); s=10**rng.uniform(-k,k,nm); K=10**rng.uniform(-k,k,nm); z=rng.uniform(0,5,nm); S=rng.choice([-1,1],nm)*np.sqrt(z*K/s)
    return s[t],S[t],K[t]
T=1200
for r in range(T):
    h,c=rng.choice(N,2,False); a,b=(h,c) if r%3==0 else rng.choice(N,2,False)
    one(*draw(1.5 if r%2 else .5),(h,c,a,b))
best=0                                                                                   # ascent: try to break the bound with four different contacts
for start in range(3):
    con=rng.choice(N,4,False); p=rng.normal(0,.5,(3,m)); cur=-1
    f=lambda p:(lambda g,K,S:readings(g,S,K,*con)['z2']/(S*S*g/K).max())(np.exp(p[0]),np.exp(p[1]),p[2])
    cur=f(p)
    for it in range(1500):
        q=p+rng.normal(0,.4,(3,m))*(rng.random((3,m))<.1); v=f(q)
        if v>cur: p,cur=q,v
    best=max(best,cur)
print('random bodies',T,'bonds',m)
for q in mx: print('  largest %-30s %.4f'%(q,mx[q]))
print('  ascent, four different contacts: %.4f'%best)
ok=all(mx[q]<=1+1e-9 for q in list(mx)[:6]) and best<=1+1e-9 and mx['z2/zmax']>.999
bad=mx['four-probe/zmax']>1 and mx['z2 with shorted seams/zmax']>1
print('controls above 1 as they must be:',bad,' peak MB %d'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
print('networks.py','PASSED' if ok and bad else 'FAILED')
