# tests on small quantum systems: Lemma 3.1 with the operators of Section 6, Q(1_bad) <= X, adaptive measurement (energy, entropy), linear spin waves up to Delta = 1
# usage: python3 quantum_test.py        numpy, scipy; last line must be RESULT ok
import numpy as np, scipy.linalg as la
rng=np.random.default_rng(3)
def spin(S):
    m=np.arange(S,-S-1,-1); Sp=np.diag(np.sqrt(S*(S+1)-m[1:]*(m[1:]+1)),1).astype(complex); return np.array([(Sp+Sp.T)/2,(Sp-Sp.T)/2j,np.diag(m)])
def grid(S,k):      # exact quadrature of coherent projectors for degree 2S*2+3
    s=spin(S); d=int(2*S+1); top=np.zeros(d); top[0]=1; u,w=np.polynomial.legendre.leggauss(k); out=[]
    for c,ww in zip(u,w):
        A=la.expm(-1j*np.arccos(c)*s[1])@top
        for ph in 2*np.pi*(np.arange(2*k)+.37)/(2*k): out.append((np.array([np.sqrt(1-c*c)*np.cos(ph),np.sqrt(1-c*c)*np.sin(ph),c]),np.exp(-1j*ph*np.diag(s[2]).real)*A,ww/2/(2*k)))
    return out
def ent(r): p=la.eigvalsh(r); p=p[p>1e-15]; return -(p*np.log(p)).sum()
def op(s,i,n): d=s.shape[-1]; return np.array([np.kron(np.kron(np.eye(d**i),a),np.eye(d**(n-i-1))) for a in s])
def dot(A,B,D): return A[0]@B[0]+A[1]@B[1]+D*A[2]@B[2]
worst=[-9]*4
# (a) five spins 1/2 and four spins 1: triangle 0,1,2 tilted, bonds to other sites
for S,n,bonds in((.5,5,[(0,1),(1,2),(0,2),(1,3),(2,3),(3,4),(2,4)]),(1,4,[(0,1),(1,2),(0,2),(1,3),(2,3)])):
    s=spin(S); O=[op(s,i,n) for i in range(n)]
    for D in(0,.5,.9):
        H=sum(dot(O[i],O[j],D) for i,j in bonds); g=1-D
        ht=.5*sum(dot(O[i],O[j],D) for i,j in((0,1),(1,2),(0,2)))+.75*S*(S+1)*np.eye(len(H)); assert la.eigvalsh(ht)[0]>-1e-10
        X=4/g*(ht/(S+1)**2+.75/(S+1)*np.eye(len(H)))
        for beta in(.3,2,20):
            r=la.expm(-beta*(H-la.eigvalsh(H)[0]*np.eye(len(H)))); r/=np.trace(r).real; tau=np.e-1
            w,U=la.eigh(np.eye(len(H))+tau*X); G=(U*np.sqrt(w))@U.conj().T; K=(U*np.log(w))@U.conj().T; q=np.trace(r@G@G).real; nu=G@r@G/q
            c=G@H-H@G; dc=np.trace(r@(G@c-c@G)).real/(2*q); F=lambda z: np.trace(z@H).real-ent(z)/beta
            Dn=F(nu)-F(r); worst[0]=max(worst[0],Dn-((np.trace(nu@K).real-np.log(q))/beta+abs(dc))); worst[1]=max(worst[1],np.log(q)-np.trace(nu@K).real)
# (b) Q(indicator bad) <= X for three spins 1/2 and 1 by Monte Carlo of coherent states
for S in(.5,1):
    s=spin(S); O=[op(s,i,3) for i in range(3)]; d=int(2*S+1); D=0; ht=.5*sum(dot(O[i],O[j],D) for i,j in((0,1),(1,2),(0,2)))+.75*S*(S+1)*np.eye(d**3); X=4*(ht/(S+1)**2+.75/(S+1)*np.eye(d**3))
    B=np.zeros((d**3,d**3),complex); N=20000; bf=[]
    for v in rng.normal(size=(N,3,3)):
        v/=np.linalg.norm(v,axis=1)[:,None]; m=v.sum(0); e=.25*(m[0]**2+m[1]**2+(v[:,2]**2).sum())
        if e<.25: continue
        ps=np.ones(1)
        for y in v:
            th=np.arccos(y[2]); ph=np.arctan2(y[1],y[0]); k=np.arange(d); from math import comb
            ps=np.kron(ps,np.array([np.sqrt(comb(d-1,j))*np.cos(th/2)**(d-1-j)*(np.sin(th/2)*np.exp(1j*ph))**j for j in range(d)]))
        B+=np.outer(ps,ps.conj())
    B*=d**3/N; worst[2]=max(worst[2],la.eigvalsh(B-X)[-1])
# (c) adaptive measurement on three spins: measure spin 0; if v_z>0 measure 1, else measure 2; re-prepare; energy shift <= S*sum(#), entropy does not decrease
for S in(.5,1):
    s=spin(S); d=int(2*S+1); g_=grid(S,4 if S==.5 else 6); O=[op(s,i,3) for i in range(3)]; I=np.eye(d)
    for D in(0,.7):
        for t in range(6):
            A=rng.normal(size=(d**3,d**3))+1j*rng.normal(size=(d**3,d**3)); r=A@A.conj().T if t%2 else np.outer(A[0],A[0].conj()); r/=np.trace(r).real; new=0*r; nm=0
            for v,a,w in g_:
                P=np.kron(np.outer(a,a.conj()),np.eye(d*d))*np.sqrt(d*w); r1=P@r@P
                for v2,a2,w2 in g_:
                    Pi=np.outer(a2,a2.conj())*np.sqrt(d*w2); P2=np.kron(np.kron(I,Pi),I) if v[2]>0 else np.kron(np.kron(I,I),Pi); new=new+P2@r1@P2
            for i,j in((0,1),(1,2),(0,2)):
                h=dot(O[i],O[j],D); worst[3]=max(worst[3],abs(np.trace((new-r)@h).real)-2*S)
            assert abs(np.trace(new)-1)<1e-9 and ent(new)>=ent(r)-1e-9
print("tilt inequality lhs-rhs max",worst[0],"ln q - Tr nu K max",worst[1],"Q(bad)-X top eigenvalue",worst[2],"energy shift minus bound",worst[3])
# (d) linear spin waves: <e_t> in the ground state (coherent law) times S, for D -> 1: finite, no divergence
def lsw(D,n=1200):
    k=(np.arange(n)+.5)/n*2*np.pi; a,b=np.meshgrid(k,k); gk=(np.cos(a)+np.cos(b)+np.cos(a-b))/3     # bonds e1,e2,e1-e2
    A=3*(1+gk*(D-.5)/1.0); B=-3*gk*(D+.5)                       # H2=S sum A a+a + B/2 (aa+h.c.), theta-stiffness A-B... 
    w=np.sqrt(np.clip((A+B)*(A-B),0,None)); return -1.5*2*S0+0, w.mean(), A.mean(), ((A/np.maximum(w,1e-9)).mean()-1)/2
S0=0
for D in(0,.5,.9,.99,1): _,wm,Am,dep=lsw(D); print("D",D,"E0/N = -1.5 S(S+1) + %.4f S"%(wm/2),"<e_t> coherent about %.4f/S"%((wm/2)/2+.75),"spin reduction about %.3f"%dep)
print("RESULT ok" if max(worst[0],worst[1],worst[3])<1e-7 and worst[2]<.02 else "RESULT FAIL")
