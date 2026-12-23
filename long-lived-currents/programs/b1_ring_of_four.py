# Tests, group b, program 1 (floating point; below 200 MB, less than a minute): the flux coordinate phi (capacitance C, inductance l)
# coupled exactly to a ring of 4 quantum rotors. Total charge 0, translation invariant sector, |n| <= 3, 2 or 1. Chebyshev propagation in time.
# usage: python b1_ring_of_four.py [control].
# Without argument: three rings with U/J = 0.5 and one with U/J = 2; the state psi of Theorem 2.2 is built, its error and its life are compared with the bounds.
# control: rings with U/J = 6 and 12 and a ring without coupling (J = 0), same start, same question "is the flux still in its interval with
# probability 0.999 at the end?". The answer must be no: these runs must end with FAIL and exit status 1.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, itertools, resource, sys, time
from scipy.special import jv
t00=time.process_time()
def guard():
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>200e6: print("STOP memory"); sys.exit(1)
    if time.process_time()-t00>150: print("STOP time"); sys.exit(1)
L=4
def basis(c):
    rep={}; orb=[]
    for s in itertools.product(range(-c,c+1),repeat=L):
        if sum(s) or s in rep: continue
        o=sorted({s[i:]+s[:i] for i in range(L)}); 
        for q in o: rep[q]=len(orb)
        orb.append(o)
    return rep,orb
def matter(c,U,J):   # h(phi)=D - J/2 (e^{i phi/L} K + h.c.); K moves one charge forwards along a bond
    rep,orb=basis(c); n=len(orb); K=np.zeros((n,n)); D=np.zeros(n)
    for a,o in enumerate(orb):
        D[a]=U/2*sum(x*x for x in o[0])
        for s in o:
            for x in range(L):
                q=list(s); q[x]-=1; q[(x+1)%L]+=1; q=tuple(q)
                if q in rep: K[rep[q],a]+=1/np.sqrt(len(o)*len(orb[rep[q]]))
    # unitary G^k multiplies charge state by exp(2 pi i k sum x n_x / L) (well defined on orbits for total charge 0)
    g=np.array([np.exp(2j*np.pi*sum(x*o[0][x] for x in range(L))/L) for o in orb])
    for o,z in zip(orb,g): assert all(abs(np.exp(2j*np.pi*sum(x*s[x] for x in range(L))/L)-z)<1e-12 for s in o)
    return D,K,g
h_=lambda D,K,J,p: np.diag(D).astype(complex)-J/2*(np.exp(1j*p/L)*K+np.exp(-1j*p/L)*K.T)
def cheb(H,psi,dt,lo,hi):
    R=(hi-lo)/2*1.02; m=(hi+lo)/2; A=(H-m*sp.identity(H.shape[0]))/R; z=R*dt; N=int(z+12*z**(1/3)+20)
    a,b=psi,A@psi; out=jv(0,z)*a-2j*jv(1,z)*b
    for k in range(2,N): a,b=b,2*(A@b)-a; out=out+2*(-1j)**k*jv(k,z)*b
    return np.exp(-1j*m*dt)*out
def run(c,U,J,C,l,T,dt,pmax=11.,M=176):
    D,K,g=matter(c,U,J); n=len(D); S=1/L
    e=lambda p: np.linalg.eigvalsh(h_(D,K,J,p))[0]
    e0=e(0); ps=np.linspace(.05,np.pi,60); a=min((e(p)-e0)/(S*p*p) for p in ps)
    ph=np.linspace(-pmax,pmax,M+2)[1:-1]; dx=ph[1]-ph[0]
    kin=sp.diags([np.full(M-1,-1.),np.full(M,2.),np.full(M-1,-1.)],[-1,0,1])/(2*C*dx*dx)
    KS=sp.csr_matrix(K); E_=sp.diags(np.exp(1j*ph/L)); X=sp.kron(E_,KS)
    H=(sp.kron(kin,sp.identity(n))+sp.kron(sp.diags(ph**2/2/l),sp.identity(n))+sp.kron(sp.identity(M),sp.diags(D))-J/2*(X+X.getH())).tocsr()
    Im=(J/2/L*(1j*X-1j*X.getH())).tocsr()     # I_m = - dh/dphi
    W=np.abs(ph-2*np.pi)<np.pi-1e-9; idx=np.repeat(W,n); HW=H[idx][:,idx].tocsc()
    w,v=sla.eigsh(HW,k=1,sigma=e0-1.,which='LM'); Ek=w[0]; Phi=np.zeros(H.shape[0],complex); Phi[idx]=v[:,0]
    th=2/(l*max(a,1e-9)*S); z=.568*np.sqrt((J*S+1/l)/C); g0=np.pi**2/8*(1-th**2)*a*S if th<1 else 0
    if g0>0:
        kap=np.sqrt(C*g0); rho=1.744*(1-th)**1.5*(1+th)**.5*np.sqrt(C*a*S); bd=41*a*S*np.exp(-rho)
        s=np.clip((np.pi-np.abs(ph-2*np.pi))*kap,0,1)
    else: kap=rho=bd=0; s=np.clip((np.pi-np.abs(ph-2*np.pi))*2,0,1)
    chi=np.where(s<.5,2*s*s,1-2*(1-s)**2)
    psi=np.repeat(chi,n)*Phi; psi/=np.linalg.norm(psi); eps=np.linalg.norm(H@psi-Ek*psi)
    cur=lambda f:(np.vdot(f,Im@f).real, sum(ph*(abs(f.reshape(M,n))**2).sum(1))/l)
    hi=sla.eigsh(H,k=1,which='LA',return_eigenvectors=False,tol=1e-3)[0]; lo=sla.eigsh(H,k=1,which='SA',return_eigenvectors=False,tol=1e-3)[0]
    c0=cur(psi); t=0; f=psi; Pout=[]; half=None
    while t<T-1e-9:
        f=cheb(H,f,dt,lo-.01*(hi-lo),hi); t+=dt; p=1-np.linalg.norm(f[idx])**2; Pout.append(p)
        if half is None and p>.5: half=t
        guard()
    ok=all(p<=(eps*dt*(i+1))**2+1e-8 for i,p in enumerate(Pout))
    print(f"U/J={U/J:.2f} C={C} l={l} n={n}: a={a:.3f} e(pi)-e(0)={e(np.pi)-e0:.3f} theta={th:.2f} E'={Ek-e0-(2*np.pi)**2/2/l:.3f}<=z={z:.3f}; rho={rho:.2f} eps={eps:.1e} bound={bd:.1e}; current {c0[0]:.4f} flux/l {c0[1]:.4f}; max P_out(t<={T})={max(Pout):.2e} P<=(eps t)^2 {ok}; half life {half}; norm-1 {np.linalg.norm(f)-1:.0e}; classical fall pi sqrt(lC)={np.pi*np.sqrt(l*C):.0f}",flush=True)
    return int(Ek-e0-(2*np.pi)**2/2/l>z)+(not ok)+(g0>0 and z<=g0 and rho>1 and eps>bd)+(abs(c0[0]-c0[1])>2*eps*np.sqrt(2*C*(3+eps))+1e-2*abs(c0[1])), max(Pout)
good=((3,2.,4.,6.,20.,240.,10.),(3,2.,4.,20.,20.,240.,10.),(3,2.,4.,60.,20.,240.,10.),(2,8.,4.,20.,20.,240.,10.))
ctrl=((2,24.,4.,20.,20.,120.,5.),(1,48.,4.,20.,20.,120.,5.),(1,48.,4.,60.,20.,240.,5.),(1,1.,1e-9,60.,20.,240.,5.))
CONTROL='control' in sys.argv[1:]; bad=0; gone=0
for a in (ctrl if CONTROL else good): b,p=run(*a); bad+=b; gone+=p>1e-3
print("time %.0f s, max rss MB %.0f"%(time.process_time()-t00,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
print("rings in which the flux left its interval with probability above 0.001:",gone,"of",len(ctrl if CONTROL else good))
bad=(gone if CONTROL else bad+gone); print("RESULT","FAIL %d"%bad if bad else "all tests passed"); sys.exit(1 if bad else 0)
