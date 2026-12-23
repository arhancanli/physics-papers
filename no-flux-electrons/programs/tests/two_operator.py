# Second set: [PS] (op) for EVERY gauge field with an adversarial h, one-orbital block, ring of 4, exact operators D_x; and the splitting of dd~_x into type (b) + O(lam).
import os; src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"two_chain.py")).read().split('if __name__')[0]; exec(src)
rng=np.random.default_rng(8)
def needed(A,lam,l,wrong=False,tries=2,it=8):   # smallest eigenvalue of l(H_A-E0) - sum[2Re conj(h)(D_x-e^{iA}D_y) - kap/2 |h|^2] over adversarial h, divided by l*lam^2
    D=words(A,lam,l); HA=H(A,lam); E0=np.linalg.eigvalsh(H(np.zeros(n),lam))[0]; kap=4*(l/U-(1-np.exp(-l*U))/U**2); best=9; bh=0
    for tr in range(tries):
        h=(rng.normal(size=n)+1j*rng.normal(size=n))*lam
        for k in range(it):
            M=l*(HA-E0*np.eye(dim))+kap/2*np.sum(abs(h)**2)*np.eye(dim); B=[D[x]-np.exp((-1j if wrong else 1j)*A[i])*D[y] for i,(x,y) in enumerate(bonds)]
            for i in range(n): X=np.conj(h[i])*B[i]; M-=X+X.conj().T
            w,v=np.linalg.eigh(M); v=v[:,0]
            if w[0]<best: best=w[0]; bh=np.sum(abs(h)**2)
            h=np.array([2/kap*np.vdot(v,B[i]@v) for i in range(n)])
    return best/(l*lam**2),bh/lam**2
for lam in (.16,.08,.04):
    o=[]
    chi=rng.uniform(-3,3,4)
    for nm,A,w in (("random",rng.uniform(-np.pi,np.pi,4),0),("twist pi",np.array([0,0,0,np.pi]),0),("flat",np.array([chi[x]-chi[y] for x,y in bonds]),0),("flat, WRONG phase",np.array([chi[x]-chi[y] for x,y in bonds]),1)):
        m,h2=needed(A,lam,6.,bool(w)); o.append(f"{nm}: {m:.3g} (|h|^2/lam^2={h2:.2g})")
    print(f"lam={lam} l=6 (op) min/(l lam^2): "+"; ".join(o),flush=True)
for lam in (.08,.04,.02):
    A=rng.uniform(-np.pi,np.pi,4); l=6.; kap=4*(l/U-(1-np.exp(-l*U))/U**2); Ud=la.expm(lam*dressing(A)); D=words(A,lam,l); r=[]
    loc=words(A*0,1e-7,l)   # block operator alone
    for x in range(n):
        p=1-qd[x]; dd=Ud.conj().T@(2/(lam*kap)*D[x])@Ud; X0=2/(1e-7*kap)*loc[x]
        r.append((np.linalg.norm((dd-Sm[x].toarray())*p[:,None]*p[None,:],2)/lam,np.linalg.norm(dd-X0,2)/lam,np.linalg.norm((X0-Sm[x].toarray())*p[:,None]*p[None,:],2)))
    r=np.max(r,0); print(f"lam={lam}: |(1-q)(dd~-S)(1-q)|/lam={r[0]:.3g}, |dd~-block part|/lam={r[1]:.3g}, pair part of block operator minus S^- {r[2]:.1e}",flush=True)
print("RESULT done MB",mem())
