"""Path weights W(sigma) by one-body determinants (no many-body matrices).
W = (J/2)^{2k} Z_up Z_dn |det G_up| |det G_dn| for a path with 2k kinks on the circle of length b.
Tests: the two lattice inequalities (9), Lemma 5, positivity; the overlap |o|^2 of Lemma 8: direct determinant against the product formula (12), and its power of n."""
import numpy as np, resource, sys
np.seterr(all='ignore')
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>95: print("STOP memory",m); sys.exit(3)
    return m
rng=np.random.default_rng(11)
def hbox(n,t0,EF,u=0.0):
    h=np.zeros((n,n)); t=np.ones(n-1); t[0]=t0
    for j in range(n-1): h[j,j+1]=h[j+1,j]=-t[j]
    h[n-1,n-1]+=u
    return h-EF*np.eye(n)
def weight(h,lam,b,kinks,s0):
    """kinks: sorted times (even number), s0: sign on [0,first kink)."""
    n=len(h); K=len(kinks); logW=0.0
    if K%2: raise ValueError
    ev={}
    for s in (1,-1):
        H=h.copy(); H[0,0]+=lam*s; e,v=np.linalg.eigh(H); ev[s]=(e,v)
    def prop(s,t): e,v=ev[s]; return (v*np.exp(-t*e))@v.T
    ts=[0.0]+list(kinks)+[b]; val=1.0
    for spin in (1,-1):
        segs=[]; s=s0
        for i in range(K+1): segs.append(prop(s*spin,ts[i+1]-ts[i])); s=-s
        # A_i = evolution 0 -> kink i ; full B
        A=[np.eye(n)]
        for S in segs: A.append(S@A[-1])
        B=A[-1]; M=np.eye(n)+B; sg,ld=np.linalg.slogdet(M); logW+=ld
        if K==0: continue
        # kink i at ts[i+1]: sign before = s0*(-1)^i ; '+ -> -' : up a*_0, dn a_0
        cre=[i for i in range(K) if (s0*(-1)**i==1)==(spin==1)]
        ann=[i for i in range(K) if i not in cre]
        # G(t,t')=<T a(t)a*(t')>: t>t': A(t)(1+B)^-1 A(t')^-1 ; t<t': -A(t) B(1+B)^-1 A(t')^-1. first column needed only
        Mi=np.linalg.inv(M); G=np.zeros((len(ann),len(cre)))
        for q,j in enumerate(cre):
            x=np.linalg.solve(A[j+1],np.eye(n)[:,0]); g=Mi@x; l=B@g
            for p,i in enumerate(ann):
                G[p,q]=(A[i+1]@g)[0] if i>j else -(A[i+1]@l)[0]
        sg,ld=np.linalg.slogdet(G)
        if sg==0: return -np.inf
        logW+=ld; val*=sg
    return logW+ (0 if K==0 else 0.0)
def combine(fa,ka,fb,kb,I):
    """fa,fb sign functions; ka kinks of a inside I; kb kinks of b outside I; returns kinks and s(0)."""
    t1,t2=I; e=1e-9; k=[t for t in ka if t1<t<t2]+[t for t in kb if t<t1 or t>t2]
    if fa(t1+e)!=fb(t1-e): k.append(t1)
    if fa(t2-e)!=fb(t2+e): k.append(t2)
    return sorted(k), fb(0.0)
def run():
    worst=[9,9,9]; cnt=0; mx=0
    for case in range(260):
        n=int(rng.integers(4,13)); t0=[1.0,np.sqrt(2)][case%2]; EF=float(rng.uniform(-1.6,1.6)); J=float(rng.uniform(0.1,2.5)); b=float(rng.uniform(1,4.2))
        h=hbox(n,t0,EF,float(rng.uniform(-1,1))); lam=J/4
        t1,t2=np.sort(rng.uniform(0.05*b,0.95*b,2)); 
        if t2-t1<0.05: continue
        K=2*int(rng.integers(0,4)); kk=np.sort(rng.uniform(0,b,K)); s0=int(rng.choice([-1,1]))
        f=lambda t: s0*(-1)**int(np.sum(kk<t))
        fm=lambda t:-f(t); P=lambda t:1; Mn=lambda t:-1
        W=lambda x,y: weight(h,lam,b,*combine(x,kk if x in (f,fm) else [],y,kk if y in (f,fm) else [],(t1,t2)))
        ab=W(f,f); mab=W(fm,f); pp=W(P,P); mp=W(fm,P); pb=W(P,f); pm=W(P,Mn); am=W(f,Mn); mpp=W(Mn,P)
        i1=(mab+pp)-(mp+pb); i2=(am+pb)-(ab+pm); L1=(mab-ab)-(pm-pp)
        cnt+=0; assert abs(mp-am)<1e-6*(1+abs(mp)), (mp,am)
        assert abs(pm-mpp)<1e-6*(1+abs(pm))
        worst=[min(worst[0],i1),min(worst[1],i2),min(worst[2],L1)]; mx=max(mx,L1); cnt+=1
    print(f"Lemma 5: {cnt} random cases; smallest log-gain (i) {worst[0]:.1e} (ii) {worst[1]:.1e} Lemma 5 {worst[2]:.1e}; largest {mx:.2f}"); assert min(worst)>-1e-9
    print("t_0   n   E_F   J   |o|^2 direct   product formula   |o|^2 n^{(1-x_0)^2}")
    for t0,EF in ((1.0,0.0),(1.0,1.1),(2**.5,-1.3)):
        for J in (0.1,0.4):
            for n0 in (25,100,300):
                n=n0
                while True:
                    ph=[1.0,-EF/t0]
                    for j in range(2,n+1): ph.append(-EF*ph[-1]-(t0 if j==2 else 1.0)*ph[-2])
                    if abs(ph[n-1])>=0.6: break          # admissible length
                    n+=1
                u=-ph[n]/ph[n-1]; h=hbox(n,t0,EF,u); lam=J/4
                hp=h.copy(); hp[0,0]+=lam; hm=h.copy(); hm[0,0]-=lam
                ep,vp=np.linalg.eigh(hp); em,vm=np.linalg.eigh(hm); N=int(np.sum(ep<0)); assert np.sum(em<0)==N+1
                D=np.hstack([vm[:,:N+1].T@vp[:,:N], vm[0,:N+1][:,None]]); o2=np.exp(2*np.linalg.slogdet(D)[1])
                Pm=-em[:N+1];Qm=-ep[:N];Pp=ep[N:];Qp=em[N+1:]
                S=lambda x,y: np.log(x[:,None]+y[None,:]).sum()
                fo=np.exp(S(Pm,Pp)+S(Qm,Qp)-S(Pm,Qp)-S(Qm,Pp))/(2*lam)
                q=np.sqrt(4-EF*EF); rho,R=(q/2/np.pi,EF/2) if t0==1 else (1/q/np.pi,0.0)   # g_0(E_F+i0)=R-i pi rho
                x0=(np.arctan2(np.pi*rho*J/4,1-J*R/4)+np.arctan2(np.pi*rho*J/4,1+J*R/4))/np.pi
                print(f"{t0:.2f} {n:4d} {EF:5.1f} {J:4.1f}  {o2:.8e} {fo:.8e}  {o2*n**((1-x0)**2):.4f}   (1-x_0)^2={(1-x0)**2:.4f}"); assert abs(o2/fo-1)<1e-7; guard()
    print("RESULT OK, memory below 95 MB")
run()
