"""Cell = m rings of four sites in a row (m=1,2), hopping t2 between equivalent sites of neighbouring rings, on-site U only.
Neighbouring cells are particle-hole mirror images; electrons hop between equivalent sites with amplitude lambda*kappa_i.
Prints: gap of the two-level cell, pair hop J0/2 (coefficient of lambda^2), ratio Delta = repulsion / pair hop."""
import sys; sys.path.insert(0,sys.argv[1])
from cells import *
def Tm(m,t2,al=0.):
    n=4*m; T=np.zeros((n,n),complex)
    for r in range(m): T[4*r:4*r+4,4*r:4*r+4]=ring(al)
    for r in range(m-1):
        for i in range(4): T[4*r+i,4*r+4+i]=T[4*r+4+i,4*r+i]=-t2
    return T
class Cell:
    def __init__(s,m,t2,U): s.n=4*m; s.T=Tm(m,t2).real; s.U=U; s.h={}; s.B={k:basis(s.n,k) for k in range(s.n+1)}; s.ix={k:{b:i for i,b in enumerate(s.B[k])} for k in s.B}
    def H(s,a,b):
        for k in (a,b):
            if k not in s.h: s.h[k]=hop(s.n,k,s.T).real
        Ta,Tb=s.h[a],s.h[b]; D=s.U*(docc(s.n,a,b)+s.n/4-(a+b)/2)
        return lambda v:Ta@v+v@Tb+D*v
    def low(s,a,b,k=2):
        f=s.H(a,b); sh=(len(s.B[a]),len(s.B[b])); d=sh[0]*sh[1]
        w,v=eigsh(LinearOperator((d,d),matvec=lambda x:f(x.reshape(sh)).ravel(),dtype=float),k=k,which='SA',tol=1e-12,v0=np.random.default_rng(1).normal(size=d)) if d>20 else np.linalg.eigh(np.array([f(e.reshape(sh)).ravel() for e in np.eye(d)]))
        o=np.argsort(w); return w[o],[v[:,j].reshape(sh) for j in o[:k]]
    def act(s,psi,a,b,i,spin,dag):
        k=a if spin==0 else b; k2=k+1 if dag else k-1; M=np.zeros((len(s.B[k2]),len(s.B[k])))
        for j,x in enumerate(s.B[k]):
            if bool(x>>i&1)!=dag: M[s.ix[k2][x^(1<<i)],j]=(-1)**bin(x&((1<<i)-1)).count('1')
        return (M@psi,(a+(1 if dag else -1),b)) if spin==0 else ((-1)**a*psi@M.T,(a,b+(1 if dag else -1)))
    def measure(s,v,sec,shift,steps=140):
        f=s.H(*sec); nrm=np.linalg.norm(v)
        if nrm<1e-9: return np.zeros(1),np.ones(1)
        q=v/nrm; Q=[q]; al=[];be=[]
        for j in range(steps):
            w=f(Q[-1]); al.append((w*Q[-1]).sum())
            for _ in range(2):
                for z in Q: w=w-(z*w).sum()*z
            b=np.linalg.norm(w)
            if b<1e-9 or j==steps-1: break
            be.append(b); Q.append(w/b)
        e,V=np.linalg.eigh(np.diag(al)+np.diag(be[:len(al)-1],1)+np.diag(be[:len(al)-1],-1)); return nrm**2*V[0]**2,e-shift
def report(m,t2,U):
    c=Cell(m,t2,U); n=c.n; h=n//2
    ea,va=c.low(h,h); eb,vb=c.low(h-1,h-1); nu=(eb[0]-ea[0])/2; E0=ea[0]+n*nu
    lev={'N=%d'%n:ea[1]+n*nu-E0,'N=%d'%(n-2):eb[1]+(n-2)*nu-E0}
    for N in range(max(0,n-5),n+5):
        if N in(n,n-2): continue
        a=(N+1)//2; lev['N=%d'%N]=c.low(a,N-a,1)[0][0]+N*nu-E0
    lev['triplets']=min(c.low(h+1,h-1,1)[0][0]+n*nu-E0,c.low(h,h-2,1)[0][0]+(n-2)*nu-E0)
    gap=min(lev.values())
    r4=[np.array([1,1,1,1])/2,np.array([1,-1,1,-1])/2,np.array([1,0,-1,0])/2**.5,np.array([0,1,0,-1])/2**.5]
    ch=[np.kron(g,r) for g in ([np.array([1.])] if m==1 else [np.array([1,1])/2**.5,np.array([1,-1])/2**.5]) for r in r4]
    def ap(psi,a,b,q,spin,dag):
        out=0
        for i in range(n):
            if q[i]: w,sec=c.act(psi,a,b,i,spin,dag); out=out+q[i]*w
        return out,sec
    Jp=0; Jz=0
    for q in ch:
        plus,minus=va[0],vb[0]; G={}
        for name,psi,a,N in (('+',plus,h,n),('-',minus,h-1,n-2)):
            v,sec=ap(psi,a,a,q,0,False); G[name,'rem']=c.measure(v,sec,E0-nu*(N-1))
            v,sec=ap(psi,a,a,q,0,True); G[name,'add']=c.measure(v,sec,E0-nu*(N+1))
        for k in ('rem','add'):   # integral (G++ - G--)^2, both spins
            w=np.concatenate([G['+',k][0],-G['-',k][0]]); e=np.concatenate([G['+',k][1],G['-',k][1]]); Jz+=2*(np.outer(w,w)/np.add.outer(e,e)).sum()
        p,sec=ap(plus,h,h,q,1,False)
        for q2 in ch:             # the pair operator has the sign of a d wave: it joins two different channels
            mm,sec2=ap(minus,h-1,h-1,q2,0,True); assert sec==sec2
            A=c.measure(p+mm,sec,E0-nu*(n-1)); B=c.measure(p-mm,sec,E0-nu*(n-1))
            w=np.concatenate([A[0],-B[0]])/4; e=np.concatenate([A[1],B[1]]); x=2*(np.outer(w,w)/np.add.outer(e,e)).sum(); Jp+=x
    print('m=%d t2=%.2f U=%.1f nu=%.5f gap=%.5f (%s) pair hop=%.4f Delta=%.4f'%(m,t2,U,nu,gap,' '.join('%s %.4f'%x for x in lev.items()),Jp,Jz/2/Jp),flush=True)
if __name__=='__main__':
    for U in (2.,3.): report(1,0,U)
    for U,t2 in ((2.,.05),(2.,.1),(2.,.2),(2.,.3),(3.,.1),(3.,.2)): report(2,t2,U)
    print('peak MB %.0f'%peak())
