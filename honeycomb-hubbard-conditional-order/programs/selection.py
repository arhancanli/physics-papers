# FLOATING POINT test of one step of Section 8 (selection), on spin rings of 6 and 8 sites cut by a mirror into halves of 3 and 4 sites.
# W = exp(-sH) + kappa sum_ab N_ab A_a x Theta(A_b), where A_0 is the evolution of the left half and A_a has one letter X_a at the cut, integrated over the window.
# Claim: if the kernel 1+kappa N on the histories is positive (|kappa| |N| <= 1), the eigenvector of W with the largest eigenvalue, read as a matrix from the
# right half to the left half, is positive, for BOTH signs of kappa.  For |kappa| |N| = 8 this must fail.
import numpy as np, sys, resource
rng=np.random.default_rng(3)
S=[np.array(a)/2 for a in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
def op(a,z,n): return np.kron(np.kron(np.eye(2**z),a),np.eye(2**(n-z-1)))
def expm(H,s): w,V=np.linalg.eigh(H); return (V*np.exp(-s*w))@V.conj().T
def run(n,s):   # n sites on the left, 2n on the ring; right half written in the order of the mirror images
    d=2**n; eps=[(-1)**z for z in range(n)]
    HL=sum(op(S[a],z,n)@op(S[a],z+1,n) for a in range(3) for z in range(n-1)); U=np.eye(1)
    for _ in range(n): U=np.kron(U,np.array([[0,1],[-1,0]]))
    Th=lambda A:U@A.conj()@U.conj().T
    X=[eps[z]*op(S[a],z,n) for z in (0,n-1) for a in range(3)]
    assert max(abs(Th(x)+e*op(S[a],z,n)).max() for x,(z,a,e) in zip(X,[(z,a,eps[z]) for z in (0,n-1) for a in range(3)]))<1e-14
    H=np.kron(HL,np.eye(d))+np.kron(np.eye(d),Th(HL))-sum(np.kron(x,Th(x)) for x in X)
    w,V=np.linalg.eigh(HL); E=np.exp(-s*w); G=np.where(abs(w[:,None]-w)>1e-10,(E[:,None]-E)/np.where(abs(w[:,None]-w)>1e-10,w-w[:,None],1),s*E[:,None])
    A=[expm(HL,s)]+[V@((V.conj().T@x@V)*G)@V.conj().T/np.sqrt(s) for x in X]   # empty word and one letter, normalised functions of the time
    W0=expm(H,s)
    def test(N,k):
        W=W0+k*sum(N[i,j]*np.kron(A[i],Th(A[j])) for i in range(7) for j in range(7)); assert abs(W-W.conj().T).max()<1e-12
        e,v=np.linalg.eigh(W); m=[]
        for j in range(len(e)):
            if e[j]<e[-1]-1e-10: continue
            psi=v[:,j].reshape(d,d)@U.conj()   # |a> x U|b*>
            M=psi@psi.conj().T; c=np.trace(psi); psi=psi*(abs(c)/c if abs(c)>1e-9 else 1)
            m.append(min(np.linalg.eigvalsh((psi+psi.conj().T)/2)[0],-abs(psi-psi.conj().T).max()))
        return min(m),len(m)
    good=[];bad=[]
    for t in range(40):
        B=rng.normal(size=(7,7)); N=B+B.T; N/=np.linalg.norm(N,2); k=rng.choice([-1,1])*rng.uniform(.3,1)
        r=test(N,k); good+=[r[0]] if r[1]==1 else []
        r=test(N,8*np.sign(k)); bad+=[r[0]] if r[1]==1 else []
    D=np.diag([0]+[1.]*6); a=test(D,-1.)[0]; b=test(D,-8.)[0]
    print('left %d sites, s=%.2f: kernel positive: %d cases, smallest eigenvalue %.1e; CONTROL |kappa N|=8: %d of %d cases break positivity, worst %.3f; N=-1 on one-letter histories: kappa=1 %.1e, kappa=8 %.3f'%(n,s,len(good),min(good),sum(x<-1e-6 for x in bad),len(bad),min(bad),a,b))
    return min(good)>-1e-9 and a>-1e-9 and min(bad)<-1e-3
ok=all([run(3,.3),run(3,1.),run(4,.5)]); print('RESULT','ok' if ok else 'BAD','peak %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); sys.exit(not ok)
