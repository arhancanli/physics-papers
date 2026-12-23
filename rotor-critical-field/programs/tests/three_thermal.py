# the inequality for T>0 on 4 rotors (ring; 2x2 torus with double bonds), all charge sectors, J=1.
import os
os.environ["OMP_NUM_THREADS"]="2"; os.environ["VECLIB_MAXIMUM_THREADS"]="2"
import numpy as np, itertools, time, resource, scipy.linalg as sl
from scipy.optimize import minimize
rng=np.random.default_rng(71); t0=time.time()
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>560: raise SystemExit("MEMORY STOP %.0f"%m)
    return m
def basis(c):
    a=np.array(list(itertools.product(range(-c,c+1),repeat=4)),dtype=int); return a
def gibbs(bonds,A,U,T,c):
    """F and C_xy=<u_x conj u_y>; sectors N>=0, N<0 by the antiunitary symmetry theta->theta, n->-n"""
    a=basis(c); tot=a.sum(1); Z=0.;C=np.zeros((4,4),complex); shift=None; F=None
    parts=[]
    for N in range(0,4*c+1):
        if N>0 and U*N*N/8./T>32: break
        b=a[tot==N]; idx={tuple(v):i for i,v in enumerate(b)}; n=len(b)
        H=np.zeros((n,n),complex); H[np.arange(n),np.arange(n)]=U/2*(b**2).sum(1)
        ops={}
        for x in range(4):
            for y in range(4):
                if x==y: continue
                r=[];s=[]
                for i,v in enumerate(b):
                    w=list(v); w[x]+=1; w[y]-=1; j=idx.get(tuple(w))
                    if j is not None: r.append(j); s.append(i)
                ops[x,y]=(np.array(r),np.array(s))           # u_x conj u_y : n_x+1, n_y-1
        for (x,y),ph in zip(bonds,A):
            r,s=ops[x,y]; np.add.at(H,(r,s),-0.5*np.exp(-1j*ph)); r,s=ops[y,x]; np.add.at(H,(r,s),-0.5*np.exp(1j*ph))
        e,v=np.linalg.eigh(H)
        if shift is None: shift=e[0]
        p=np.exp(-(e-shift)/T); keep=p>1e-17; p=p[keep]; v=v[:,keep]
        g=1. if N==0 else 2.
        Z+=g*p.sum(); rho=(v*p)@v.conj().T
        for (x,y),(r,s) in ops.items(): C[x,y]+=g*rho[s,r].sum()   # Tr rho O, O_{r s}=1
        C[np.arange(4),np.arange(4)]+=g*p.sum()
    mem(); return shift-T*np.log(Z), C/Z
def lap(bonds,A):
    D=np.zeros((4,4),complex)
    for (x,y),ph in zip(bonds,A):
        D[x,x]+=1;D[y,y]+=1;D[x,y]-=np.exp(1j*ph);D[y,x]-=np.exp(-1j*ph)
    return D
f=lambda M,g:(lambda e,v:(v*g(e))@v.conj().T)(*np.linalg.eigh((M+M.conj().T)/2))
tr=lambda M:np.trace(M).real
ring=[(0,1),(1,2),(2,3),(3,0)]
tor=[(0,1),(1,0),(2,3),(3,2),(0,2),(2,0),(1,3),(3,1)]
def generic(TT,S,D,C,U,T,dF):
    Si=np.linalg.inv(S); K=Si@TT@C@TT.conj().T
    gain=.5*tr((D@TT+TT.conj().T@D-TT.conj().T@D@TT)@C)
    fis=.5*tr(D@S)+U/4*tr(Si@TT@TT.conj().T)
    ld=np.linalg.slogdet(np.eye(4)+K)[1]
    return (gain-dF)/(fis+T*ld),(gain-dF)/(fis+T*tr(K)),(gain-dF)/fis
worst={}
def up(k,v,info=None):
    if k not in worst or v>worst[k][0]: worst[k]=(float(v),info)
for name,bonds in (("ring4",ring),("torus2x2",tor)):
    for U,T,c in ((.5,.1,5),(1.,.2,5),(1.,.5,5),(2.,.5,4),(3.,.3,4),(3.,1.,5),(6.,1.,4)):
        r=U/2; tau=T
        F0,C0=gibbs(bonds,np.zeros(len(bonds)),U,T,c)
        F0b=gibbs(bonds,np.zeros(len(bonds)),U,T,c-1)[0]
        line=[]
        for k in range(3):
            A=rng.uniform(-np.pi,np.pi,len(bonds))*(1. if k else .35)
            FA,C=gibbs(bonds,A,U,T,c); dF=FA-F0; D=lap(bonds,A); l=np.linalg.eigvalsh(D)[0]
            up("neg dF",-dF)
            ns=lambda x:(tau+np.sqrt(tau**2+r*x))/x; N=f(D,ns); ss=f(D,lambda x:np.sqrt(tau**2+r*x)); Q=f(D,lambda x:x*ns(x)**2)
            # (a) generic T,S: optimise the ratio needed/allowed, start at S=NYN,T=NY
            def unpack(p):
                TT=(p[:16]+1j*p[16:32]).reshape(4,4); G=(p[32:48]+1j*p[48:64]).reshape(4,4); return TT,G@G.conj().T+1e-9*np.eye(4)
            for st in range(3):
                G=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4)); Y=(G@G.conj().T)*rng.choice([.02,.1,.3])*l
                TT=N@Y; S=N@Y@N; S=(S+S.conj().T)/2; L=np.linalg.cholesky(S+1e-12*np.eye(4))
                p0=np.concatenate([TT.real.ravel(),TT.imag.ravel(),L.real.ravel(),L.imag.ravel()])
                for j,key in ((0,"generic logdet"),(1,"generic trace"),(2,"CONTROL no entropy")):
                    o=minimize(lambda p:-generic(*unpack(p),D,C,U,T,dF)[j],p0,method="L-BFGS-B",options=dict(maxiter=60))
                    up(key,-o.fun,(name,U,T,k))
            # (b) matrix equation, W=s W0
            for st in range(200):
                herm=st%2
                if herm: G=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4)); W0=G@np.diag(rng.uniform(0,1,4)**3)@G.conj().T
                else: W0=np.diag(rng.uniform(0,1,4)**rng.choice([1,4])).astype(complex)
                Dm=f(D,lambda x:x**-.5); W0=W0/np.linalg.eigvalsh(Dm@W0@Dm)[-1]
                s=rng.uniform(.0,.25)*.9999; W=s*W0; es=1-np.sqrt(1-4*s)
                Qh=f(Q,np.sqrt); P=Qh@W@Qh; Yt=ss-f(ss@ss-P,np.sqrt); Y=np.linalg.inv(Qh)@Yt@np.linalg.inv(Qh)
                TT=N@Y; S=N@Y@N; Si=np.linalg.inv(S)
                br=D@TT+TT.conj().T@D-TT.conj().T@D@TT-2*tau*TT.conj().T@Si@TT
                up("residual bracket=W",abs(br-W).max()/max(1,abs(W).max())); up("Y not positive",-np.linalg.eigvalsh(Yt)[0]); up("Yt-es s* (max eig)",np.linalg.eigvalsh(Yt-es*ss)[-1])
                cost=.5*tr(D@S)+U/4*tr(Si@TT@TT.conj().T); h=ss@np.linalg.inv(D@N)
                up("cost formula",abs(cost-tr(h@Yt))/cost)
                bound=(1+2*es)*.5*tr(W@N); up("cost/bound",cost/bound,(round(float(s),3),herm)); up("cost/((1+e/(1-e/2)) form)",cost/(.5*tr(W@N)*(1+es/(1-es/2))))
                need=.5*tr(W@C)-dF; up("needed/exact cost "+("Herm" if herm else "mult"),need/cost,(name,U,T)); up("needed/bound "+("Herm" if herm else "mult"),need/bound,(name,U,T))
            line.append("%.4f"%dF)
        print(f"{name} U {U} T {T} cut {c} F0 {F0:.6f} change with cut-1 {F0b-F0:+.1e} dF {line} t {time.time()-t0:.0f}s",flush=True)
for k,v in worst.items(): print("  ",k,v)
bad=worst["generic logdet"][0]>1 or worst["cost/bound"][0]>1 or worst["needed/exact cost mult"][0]>1 or worst["needed/exact cost Herm"][0]>1 or worst["neg dF"][0]>1e-8
print("RESULT thermal violation:",bad,"rss MB %.0f"%mem())
