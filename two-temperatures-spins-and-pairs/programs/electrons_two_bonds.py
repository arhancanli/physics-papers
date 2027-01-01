"""Electrons with Jordan-Wigner signs at T > 0: two vertices v, w joined by one or two bonds (two bonds form one face).
Orbitals of a vertex: site orbitals a1, a2 and one end of every bond. 6 or 8 orbitals, 4096 or 65536 states.
Tests: (1) the trace over ALL electron states equals the sum over broken sets, Z2 fields and hard-core holes (Theorem 1),
(2) the same for <q_v* q_w>, (3) the bounds of Theorem 2, (4) period of the twist. Controls that must fail are marked."""
import itertools, math, resource, sys
import numpy as np, scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
FAIL=0
def say(ok,txt,ctrl=False):
    global FAIL; good=(not ok) if ctrl else ok; FAIL+=not good
    print(('ok   ' if good else 'FAIL ')+(' control, must fail: ' if ctrl else '')+txt)
class Model:
    def __init__(s,nb):
        s.nb=nb; m=2+nb; s.m=m; n=4*m; D=1<<n; s.D=D; st=np.arange(D)
        pc=np.array([bin(i).count('1') for i in range(1<<min(n,16))],dtype=np.int8)
        def c(j):
            i=st[(st>>j)&1==1]; sg=1-2*(pc[i&((1<<j)-1)]%2)
            return sp.csr_matrix((sg.astype(float),(i^(1<<j),i)),shape=(D,D))
        s.C=[c(j) for j in range(n)]; I=sp.identity(D,format='csr')
        orb=lambda V,o:V*m+o
        s.occ=[((st>>2*o)&1)+((st>>(2*o+1))&1) for o in range(2*m)]
        s.Ne=sum(s.occ)
        cd=lambda o,sp_:s.C[2*o+sp_].T.tocsr()
        sing=lambda a,b:(cd(a,0)@cd(b,1)-cd(a,1)@cd(b,0))/math.sqrt(2)
        s.sets=[frozenset(A) for r in range(0,m+1,2) for A in itertools.combinations(range(m),r)]
        s.E=[];s.P=[]
        for V in (0,1):
            empty=sp.diags((sum(s.occ[orb(V,o)] for o in range(m))==0).astype(float)).tocsr(); S={}
            for A in s.sets:
                L=sorted(A); X=empty              # a1,a2 first: if both are in A they form one singlet
                for k in range(0,len(L),2): X=sing(orb(V,L[k]),orb(V,L[k+1]))@X
                S[A]=X
            s.E.append(lambda A1,A,S=S:S[A1]@S[A].T)
            s.P.append(sum(S[A]@S[A].T for A in s.sets).tocsr())
        s.T=[]
        for l in range(nb):
            e=2+l; tot=sp.csr_matrix((D,D))
            for i in (0,1):
                for f in (0,1):
                    a=sum(s.E[0](A^{i,e},A) for A in s.sets if i not in A and (e in A)==bool(f))
                    b=sum(s.E[1](B^{i,e},B) for B in s.sets if i in B and (e in B)==(not f))
                    tot=tot+a@b
            s.T.append(tot.tocsr())
        s.nl=[s.occ[orb(0,2+l)]+s.occ[orb(1,2+l)] for l in range(nb)]
        s.Bp=None
        if nb==2:
            R=sp.diags(((s.nl[0]==1)&(s.nl[1]==1)).astype(float)).tocsr(); x={2,3}
            s.Bp=(R@sum(s.E[0](A^x,A) for A in s.sets)@sum(s.E[1](A^x,A) for A in s.sets)).tocsr()
        s.nv=[sum(s.occ[orb(V,o)] for o in range(m)) for V in (0,1)]
        s.q=[((s.C[2*orb(V,1)+1]@s.C[2*orb(V,0)]-s.C[2*orb(V,1)]@s.C[2*orb(V,0)+1])/math.sqrt(2)).tocsr() for V in (0,1)]
        s.sz=[sum((((st>>2*orb(V,o))&1)-((st>>(2*orb(V,o)+1))&1))/2. for o in range(m)) for V in (0,1)]
        s.bare=sum(s.C[2*orb(0,i)+a].T@s.C[2*orb(1,i)+a] for i in (0,1) for a in (0,1)).tocsr()
    def H(s,J,t,K,U,bare=0.,phase=None):
        I=sp.identity(s.D,format='csr'); H=sp.diags(U*sum((x-1.)**2 for x in s.nl)).tocsr()
        for V in (0,1): H=H+J/2*(I-s.P[V])@sp.diags(1.+s.nv[V])
        ph=phase or [1]*s.nb
        for l in range(s.nb): X=ph[l]*s.T[l]; H=H-t*(X+X.conj().T)
        if s.nb==2: H=H-K/2*s.Bp
        if bare: H=H-bare*(s.bare+s.bare.T)
        return H.tocsr()
    def solve(s,H):
        A=abs(H)>1e-13; n,lab=connected_components(A); order=np.argsort(lab,kind='stable'); cut=np.searchsorted(lab[order],np.arange(n+1)); out=[]
        s.lab=lab
        for k in range(n):
            ix=order[cut[k]:cut[k+1]]; h=H[ix][:,ix].toarray(); out.append((ix,)+tuple(np.linalg.eigh(h)))
        return out
def gibbs(M,blocks,beta,nu):
    """list of blocks of exp(-beta(H-nu N_h)), N_h = 4 + nb - N_e"""
    out=[];Z=0
    for ix,w,v in blocks:
        g=(v*np.exp(-beta*(w-nu*(4+M.nb-M.Ne[ix[0]]))))@v.conj().T; out.append((ix,g)); Z+=np.trace(g).real
    return out,Z
def mean(rho,X): return sum(float(X[ix][:,ix].multiply(g.T).sum().real) for ix,g in rho)
def dmean(rho,d): return sum(float((d[ix]*np.diag(g).real).sum()) for ix,g in rho)
def holes(nb,J,t,K,U,nu,beta):
    """right-hand side of Theorem 1: everything from occupation numbers and hard-core bosons, no electrons"""
    z=math.exp(beta*nu); m=2+nb; mult=(1,2,1); Z=0.;C=0.
    X=np.array([[0,1.],[0,0]]); b=[np.kron(X,np.eye(2)),np.kron(np.eye(2),X)]; N=np.diag([0,1,1,2]); par=np.diag([1,-1,-1,1])
    def boson(r):       # one flavour, two sites, amplitude r; traces of g, par g, g b_v b_w*, par g b_v b_w*
        h=-t*r*(b[0].T@b[1]+b[1].T@b[0]); w,v=np.linalg.eigh(h); g=(v*np.exp(-beta*w))@v.T@np.diag(z**np.diag(N)); Y=b[0]@b[1].T
        return [np.trace(x) for x in (g,par@g,g@Y,par@g@Y)]
    def add(wt,r,even):
        nonlocal Z,C
        a,p,c,cp=boson(r); s=1 if even else -1; Z+=wt*(a*a+s*p*p)/2; C+=wt*(c*c+s*cp*cp)/2
    for nl in itertools.product((0,1,2),repeat=nb):           # nothing broken at the vertices
        bad=[x for x in nl if x!=1]; wt=math.exp(-beta*U*len(bad))*z**sum(1-x for x in nl)
        good=nb-len(bad); even=(4+good+sum(bad))%2==0
        if good==2:
            for u in (1,-1): add(wt*math.exp(beta*K/2*u),1+u,even)
        elif good==1: add(wt,1,even)
        else:                                                  # two separate vertices, each with its own parity
            e=sum(x//2 for x in nl); one=sum(z**k*math.comb(2,k) for k in range(3) if (2-k+e)%2==0); Z+=wt*one*one
    vec=list(itertools.product((0,1,2),repeat=m))
    def cnt(o): tot=math.prod(mult[x] for x in o); g=int(max(o)<=1 and sum(o)%2==0); return tot-g,g
    for o in vec:
        for p in vec:
            bo,go=cnt(o);bp,gp=cnt(p); ways=bo*bp*math.exp(-beta*J/2*(2+sum(o)+sum(p)))+bo*gp*math.exp(-beta*J/2*(1+sum(o)))+go*bp*math.exp(-beta*J/2*(1+sum(p)))
            Z+=ways*math.exp(-beta*U*sum((o[2+l]+p[2+l]-1)**2 for l in range(nb)))*z**(4+nb-sum(o)-sum(p))
    return Z,C
def pbar(M,J,nu,T):        # Theorem 2 for 2m one-electron states per vertex
    n=2*M.m; X=math.exp(-(J/2-abs(nu))/T); return n*math.exp(-abs(nu)/T)*(1+X)**(n-1)*math.exp(-J/T), n/4*(1+X)**(n-2)*math.exp(-(J+abs(nu))/T)
if __name__=='__main__':
    for nb in (1,2):
        M=Model(nb); worst=[0,0]; rat=[9e9,9e9]; cases=[(10,1,2,3,0,.7),(4,3,1,0,-.5,.5),(6,1,0,1,-1,1.5),(3,5,4,.5,0,.4),(12,2,3,2,-2,1.1)]; big=0;uncor=0;shr=[9e9,9e9]
        for J,t,K,U,nu,beta in cases:
            H=M.H(J,t,K,U); com=max(abs(H@P-P@H).max() for P in M.P); assert com<1e-12
            bl=M.solve(H); big=max(big,max(len(x[0]) for x in bl)); rho,Z=gibbs(M,bl,beta,nu); Zb,Cb=holes(nb,J,t,K,U,nu,beta)
            C=mean(rho,(M.q[0].T@M.q[1]).tocsr()); worst=[max(worst[0],abs(Z/Zb-1)),max(worst[1],abs(C/Cb-1) if Cb>1e-12 else abs(C))]
            pb,cb=pbar(M,J,nu,1/beta); br=1-mean(rho,M.P[0])/Z; s2=dmean(rho,M.sz[0]**2)/Z; rat=[min(rat[0],pb/br),min(rat[1],cb/s2)]
            p2,c2=pbar(M,(1.3 if nb==1 else 2)*J,nu,1/beta); shr=[min(shr[0],p2/br),min(shr[1],c2/s2)]
            uncor=max(uncor,abs(dmean(rho,M.sz[0]*M.sz[1])/Z))
        print(f'{nb} bond(s), {M.D} states, largest block {big}')
        say(max(worst)<1e-9,f'trace and pair correlation of electrons = sum over fields of holes: relative errors {worst[0]:.1e} {worst[1]:.1e}')
        say(min(rat)>=1,f'broken singlets and mean S_z^2 below the bounds, bound/value >= {rat[0]:.3f} {rat[1]:.3f}')
        say(min(shr)>=1,f'bounds with J larger by a factor {1.3 if nb==1 else 2}: {shr[0]:.3f} {shr[1]:.3f}',ctrl=True)
        say(uncor<1e-12,f'no correlation between the spins of v and w {uncor:.1e}')
        a=M.H(5,1,1,2,phase=[np.exp(.3j)]*nb); b=M.H(5,1,1,2,phase=[np.exp(1j*(.3+math.pi))]*nb)
        W=sp.diags((-1.)**sum(M.occ[2+l] for l in range(nb))); say(abs(W@a@W-b).max()<1e-12,'phase pi on all bonds between v and w is removed by a unitary (period h/2e)')
        if nb==1:
            H=M.H(8,1,0,2); bl=M.solve(H); beta=.8; rho,Z=gibbs(M,bl,beta,0); pb,_=pbar(M,8,0,1/beta); V={k:(x,w,v) for k,(x,w,v) in enumerate(bl)}
            lab=M.lab; c=M.C[0]; r=9e9; r2=9e9; tr=[]
            for ix,w,v in bl:
                sub=c[:,ix]; hit=np.unique(lab[np.unique(sub.nonzero()[0])]) if sub.nnz else []
                for k in hit: jx,w2,v2=V[k]; tr.append((w[None,:].repeat(len(w2),0),w2[:,None]-w[None,:],(v2.T@(sub[jx]@v))**2))
            for om in (-8,-4,0,2,4,6):
                s=sum((np.exp(-beta*a)*g*(d<=om+1e-9)).sum() for a,d,g in tr)/Z; r=min(r,(1+math.exp(beta*om))*pb/max(s,1e-99)); r2=min(r2,(1+math.exp(beta*om))*pbar(M,14,0,1/beta)[0]/max(s,1e-99))
            say(r>=1,f'weight for taking out one electron, six energies, bound/value >= {r:.2f}'); say(r2>=1,f'the same with J = 14 in the bound for J = 8: {r2:.1e}',ctrl=True)
            for T in (.4,):
                H=M.H(8,1,0,2,bare=1.); rho,Z=gibbs(M,M.solve(H),1/T,0); br=1-mean(rho,M.P[0])/Z
                say(br<=pbar(M,8,0,T)[0],f'a model with an additional hop of single electrons, amplitude 1, J = 8, T = {T}: broken {br:.1e}, bound {pbar(M,8,0,T)[0]:.1e}',ctrl=True)
    print('failures',FAIL,' peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20); sys.exit(FAIL>0)
