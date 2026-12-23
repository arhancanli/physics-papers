# Test set two, floating point, written separately from set one: the whole protocol on the 2x2x2 torus (three dimensions, 8 sites, double bonds with independent random
# phases, so there is flux everywhere) and on the ring of 6.  f is carried as E[conj(f_x) rho] and E<f,Delta f> as a number.  The program stops itself at 500 MB.
import numpy as np, sys, resource
from functools import reduce
from scipy.linalg import solve_sylvester
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>500: print("STOP memory",m); sys.exit(1)
rng=np.random.default_rng(20261223)
H=lambda M:(M+M.conj().T)/2
def fun(M,f): l,u=np.linalg.eigh(H(M)); return (u*f(l))@u.conj().T
def torus(dims):
    sites=list(np.ndindex(*dims)); ix={c:i for i,c in enumerate(sites)}; b=[]
    for c in sites:
        for m in range(len(dims)):
            e=list(c); e[m]=(e[m]+1)%dims[m]; b.append((ix[c],ix[tuple(e)]))
    return len(sites),b,np.array([(-1)**sum(c) for c in sites])
def case(name,dims,scale,s,muf,rounds):
    d=len(dims); V,b,ep=torus(dims); n2=2**V; A=scale*rng.uniform(-np.pi,np.pi,len(b)); h=np.zeros((V,V),complex)
    for (x,y),a in zip(b,A): h[x,y]+=np.exp(1j*a); h[y,x]+=np.exp(-1j*a)
    D=2*d*np.eye(V)-h; w=rng.random(V)**2+.02; q=fun(D,lambda l:l**-.5); w/=np.linalg.eigvalsh(H(q@np.diag(w)@q))[-1]; W=np.diag(w).astype(complex)
    mu=muf*(d*(d+1))**.25; psi=rng.normal(size=n2)+1j*rng.normal(size=n2); psi/=np.linalg.norm(psi); rho=np.outer(psi,psi.conj())
    occ=(np.arange(n2)[:,None]>>np.arange(V)[::-1])&1                        # site 0 = first Kronecker factor; bit 1 = particle (spin up)
    low=np.array([[0.,1.],[0.,0.]])                                         # S^-: |1> -> |0>, basis (0,1)
    Sm=lambda x:reduce(np.kron,[low if y==x else np.eye(2) for y in range(V)])
    S=[Sm(x) for x in range(V)]; hopmean=lambda r:np.array([[np.sum(r.T*(S[x].T@S[y])) for y in range(V)] for x in range(V)])      # <S+_x S-_y>
    g0=hopmean(rho)
    def ZK(sg,Vh,variant):
        Di=np.linalg.inv(D-sg*W); 
        om=fun((Di+ep[:,None]*Di*ep)/2,lambda l:l**-.5) if variant!="noeven" else fun(Di,lambda l:l**-.5)
        Z=H(solve_sylvester(om,om,W)); return Z,Vh@Di@om@Z
    def run(n,variant="paper"):
        hh=s/n; Vh=np.eye(V,dtype=complex); e2=np.ones(V); sched=[]; gain=noise=dist=0.
        for i in range(n):                                                     # sigma upwards = time backwards; midpoint rule
            Z0,T0=ZK(i*hh,Vh,variant); Z1,T1=ZK((i+.5)*hh,Vh-hh/2*T0,variant); em=e2+hh/2*np.diag(Z0).real/mu; el=em**-.5
            Dm=el[:,None]*Z1/mu*el; Dm=Dm.real.astype(complex) if variant=="real" else Dm
            sched.append((Dm,T1*el)); gain+=hh/2*np.sum(w/em); noise+=hh*mu/2*np.trace(Z1).real; dist+=hh*np.diag(Dm).real/2
            e2=e2+hh*np.diag(Z1).real/mu; Vh=Vh-hh*T1
        lam=dist; sched=sched if variant=="timeorder" else sched[::-1]
        r=rho.copy(); rf=np.zeros((V,n2,n2),complex); lin=0; quad=0.           # rf[x] = E[conj(f_x) rho]
        for Dm,Tp in sched:
            c=fun(Dm,np.sqrt); B=Tp@np.linalg.inv(c)
            for j in range(V):
                for u in (1,1j):                                              # X = conj(u)L + u L^*: u=1: L+L^*, u=i: -i(L-L^*)
                    co=np.conj(u)*c[j]; U=[]; lev=np.zeros(n2)
                    for x in range(V):
                        a=abs(co[x]); ph=co[x]/a if a>1e-14 else 1.            # one-site operator co S^- + h.c. = a (ph|0><1| + h.c.), eigenvalues +-a
                        U.append(np.array([[ph,ph],[1,-1]])/np.sqrt(2)); lev+=a*(1-2*occ[:,x])
                    U=reduce(np.kron,U); Ud=U.conj().T
                    g=np.exp(-hh*(lev[:,None]-lev[None,:])**2/8); m=np.sqrt(hh)*(lev[:,None]+lev[None,:])/2; bb=B[:,j]*u*np.sqrt(hh)/2    # f gets bb*zeta
                    R=Ud@r@U; RF=Ud@rf@U; lv=np.sqrt(hh)*lev
                    quad+=2*np.real(np.sum(np.array([np.sum(np.diag(RF[x])*lv) for x in range(V)])*(D@bb)))+np.real(bb.conj()@D@bb)*np.sum(np.diag(R).real*(1+lv**2))
                    RF=RF+bb.conj()[:,None,None]*(R*m); r=U@(g*R)@Ud; rf=U@(g*RF)@Ud
            guard()
        DS=[sum(D[x,y]*S[y] for y in range(V)) for x in range(V)]; lin=sum(np.sum(rf[x].T*DS[x]) for x in range(V))
        g1=hopmean(r); o=np.exp(-lam); bond=max(abs(g1[x,y]-o[x]*o[y]*g0[x,y]) for x,y in b)
        return 2*lin.real-quad,gain-noise,bond,np.abs(Vh.conj().T@D@Vh-(D-s*W)).max(),np.abs(np.diag(g1+0)-np.diag(g0)).max()
    print("CASE",name,"flux random, l_1 = %.3f, mu/j^(1/2) = %.2f, s = %.2f, min W/max W = %.3f"%(np.linalg.eigvalsh(D)[0],muf,s,w.min()/w.max()))
    prev=None
    for n in rounds:
        a,f,bo,ur,_=run(n); print("  rounds %3d simulated %.7f formula %.7f difference %+.1e%s | hopping factor error %.1e | V^*DeltaV-Delta_s %.1e"%(n,a,f,a-f,"" if prev is None else " ratio %.2f"%(prev/(a-f)),bo,ur),flush=True); prev=a-f
    for v in ("timeorder","real","noeven"):
        n=rounds[-2]; a,f,bo,ur,_=run(n,v); print("  CONTROL %-9s rounds %d difference %+.1e hopping factor error %.1e"%(v,n,a-f,bo),flush=True)
case("ring 6",(6,),1.,.6,1.3,(8,16,32,64))
case("2x2x2",(2,2,2),1.,.8,.6,(4,8,16))
print("END rss MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
