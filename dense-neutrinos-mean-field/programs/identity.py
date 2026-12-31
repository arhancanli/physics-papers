# Tests of Section 3, of the growth formula of Section 5 and of the coefficients of Section 2 on finite models. Floating point; not part of the proofs.
# Model: m = 3 modes, random Hermitian T, random antisymmetrised two-body matrix K, random mixed quasi-free start.
import numpy as np, itertools, sys, resource
from scipy.linalg import expm, sqrtm
rng=np.random.default_rng(7); m=3; d=lambda A:A.conj().T; ok=True
def jw(k):
    Z=np.diag([1.,-1]); a=np.array([[0,1.],[0,0]]); out=[]
    for j in range(k):
        M=np.eye(1)
        for i in range(k): M=np.kron(M,Z if i<j else a if i==j else np.eye(2))
        out.append(M.astype(complex))
    return out
def rh(k): A=rng.normal(size=(k,k))+1j*rng.normal(size=(k,k)); return (A+d(A))/2
T=rh(m); K=(rh(m*m)*.6).reshape(m,m,m,m); K=(K-K.transpose(1,0,2,3)-K.transpose(0,1,3,2)+K.transpose(1,0,3,2))/4; idx=list(itertools.product(range(m),repeat=4))
w=np.linalg.eigh(rh(m))[1]; G0=(w*np.array([.15,.5,.8]))@d(w); a=jw(m)
H=sum(T[i,j]*d(a[i])@a[j] for i in range(m) for j in range(m))+.5*sum(K[i,j,k,l]*d(a[i])@d(a[j])@a[l]@a[k] for i,j,k,l in idx)
ev,U=np.linalg.eigh(G0); rho=np.eye(2**m,dtype=complex)
for x in range(m): b=sum(U[i,x].conj()*a[i] for i in range(m)); nb=d(b)@b; rho=rho@(ev[x]*nb+(1-ev[x])*(np.eye(2**m)-nb))
one=lambda r:np.array([[np.trace(r@d(a[j])@a[i]) for j in range(m)] for i in range(m)]); C=jw(2*m); c,dd=C[:m],C[m:]; u0=sqrtm(np.eye(m)-G0); v0=sqrtm(G0); Nop=sum(d(x)@x for x in C)
def run(ex,h=.02,steps=60):
    hf=lambda G:T+(2*np.einsum('ijkl,lj->ik',K,G) if ex else np.einsum('ijkl,lj->ik',K,G))          # K is antisymmetrised, 2 x = direct and exchange part; 1 x = half of it (control)
    def Q(Ut):
        X=[sum((Ut@u0)[i,j]*c[j] for j in range(m)) for i in range(m)]; Y=[sum((Ut@v0)[i,j]*d(dd[j]) for j in range(m)) for i in range(m)]; P={}
        for i,j,k,l in idx:
            f=[(d(X[i]),1),(d(Y[i]),0)],[(d(X[j]),1),(d(Y[j]),0)],[(Y[l],1),(X[l],0)],[(Y[k],1),(X[k],0)]
            for ch in itertools.product((0,1),repeat=4):
                o=[f[q][ch[q]] for q in range(4)]; p=[q for q in range(4) if o[q][1]]+[q for q in range(4) if not o[q][1]]; sg=(-1)**sum(p[x]>p[y] for x in range(4) for y in range(x+1,4)); M=o[p[0]][0]
                for q in p[1:]: M=M@o[q][0]
                n=sum(z[1] for z in o); P[n]=P.get(n,0)+.5*sg*K[i,j,k,l]*M
        return P
    xi=np.zeros(4**m,complex); xi[0]=1; Ut=np.eye(m,dtype=complex); rhs=lambda Ut,xi:(-1j*hf(Ut@G0@d(Ut))@Ut,-1j*(sum(Q(Ut).values())@xi))
    for s in range(steps):
        k1=rhs(Ut,xi); k2=rhs(Ut+h/2*k1[0],xi+h/2*k1[1]); k3=rhs(Ut+h/2*k2[0],xi+h/2*k2[1]); k4=rhs(Ut+h*k3[0],xi+h*k3[1]); Ut=Ut+h/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); xi=xi+h/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
    t=h*steps; E=expm(-1j*H*t); exact=one(E@rho@d(E)); P=[sum((Ut@u0)[i,j]*c[j]+(Ut@v0)[i,j]*d(dd[j]) for j in range(m)) for i in range(m)]; q=Q(Ut); av=lambda M:xi.conj()@M@xi
    via=np.array([[av(d(P[j])@P[i]) for j in range(m)] for i in range(m)]); return abs(exact-via).max(),abs(exact-Ut@G0@d(Ut)).max(),av(Nop).real,2*(xi.conj()@Nop@rhs(Ut,xi)[1]).real,8*av(q[4]).imag+4*av(q[3]).imag,av(sum(d(x)@x for x in c)-sum(d(x)@x for x in dd)).real
e,hfe,n,dn,fm,ch=run(True); g=max(abs(one(rho)-G0).max(),0); ok&=e<1e-7 and abs(dn-fm)<1e-6 and abs(ch)<1e-12 and g<1e-12
print('start state: one-particle matrix, defect %.1e'%g); print('exact against fluctuation vector: %.1e;  exact against Hartree-Fock alone: %.4f'%(e,hfe)); print('n = %.5f, dn/dt = %.8f, 8 Im<Q+> + 4 Im<X31> = %.8f, #c-#d = %.0e'%(n,dn,fm,ch))
e2=run(False)[0]; ok&=e2>1e-3; print('CONTROL half of the mean field gives the exact matrix too: %s (%.3f)'%('ACCEPTED' if e2<1e-3 else 'refused',e2))
s=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.diag([1,-1]).astype(complex)]; X=rh(2)+1j*rh(2); I=np.eye(2); L=X-sum(q@X@q for q in s); x=abs(L-2*(X-np.trace(X)*I)).max(); eps=np.array([[0,1],[-1,0]])
F=np.einsum('ac,bd->abcd',I,I)-sum(np.einsum('ac,bd->abcd',q,q) for q in s); y=abs(F-2*np.einsum('ab,cd->abcd',eps,eps)).max()
def sp(n,h): w,v=np.linalg.eigh(sum(n[i]*s[i] for i in range(3))); return v[:,0 if h<0 else 1]
z=0
for _ in range(20):
    p,q=[v/np.linalg.norm(v) for v in rng.normal(size=(2,3))]; up,uq,vq=sp(p,-1),sp(q,-1),sp(q,1); Pq=np.outer(uq,uq.conj()); Vq=np.outer(vq,vq.conj()); z=max(z,abs((up.conj()@(I-Pq)@up).real-(1-p@q)/2),abs((up.conj()@(I-Vq)@up).real-(1+p@q)/2),abs(abs(up[0]*uq[1]-up[1]*uq[0])**2-(1-p@q)/2))
ok&=max(x,y,z)<1e-12; print('Fierz identities of Section 2 and angular factors: defects %.0e %.0e %.0e'%(x,y,z))
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3))); print('RESULT ok' if ok else 'RESULT FAIL')
