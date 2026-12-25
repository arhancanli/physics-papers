# Separate program for the one-dimensional helium atom in atomic units (no line in common with a2 and a3): configuration interaction in the orbitals
# of the ion, exact Fock space of 9 modes with up to M+2 photons, all terms of the coupling, Chebyshev expansion of the motion.
# H_el = p1^2/2 + p2^2/2 - 2/sqrt(x1^2+1) - 2/sqrt(x2^2+1) + 1/sqrt((x1-x2)^2+1);  H = H_el + sum_j w_j n_j + g (p1+p2) sum_j sqrt(dw)(a_j+a_j^*).
# Incoming state as in the paper: a^*(f_{-T})^M Phi_g / sqrt(M!) with the ground state Phi_g of the COUPLED system.  "out" = one electron beyond RR.
# usage: [RR=15] [ECUT=2.6] python b2_atom_ci.py E,W,g,M,J,X,T[,L] ...   E = photon energy - I, W width, M photons, J modes, X extra photons, times -T..T, L lines
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check()
import itertools, math
mem = lambda: guard.mem(600)
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from scipy.special import jv
h=0.4; n=401; x=(np.arange(n)-n//2)*h; na,nb=14,150
d=np.arange(n)[:,None]-np.arange(n)[None,:]; sg=(-1.0)**d
with np.errstate(divide='ignore'): T1=np.where(d==0,np.pi**2/6,sg/np.where(d==0,1,d)**2)/h**2; Dx=np.where(d==0,0,sg/np.where(d==0,1,d))/h   # sinc grid
v=-2/np.sqrt(x*x+1); eps,phi=np.linalg.eigh(T1+np.diag(v)); eps,phi=eps[:nb],phi[:,:nb]        # phi orthonormal as vectors
par=np.sign((phi*phi[::-1]).sum(0))
A,B=np.array([(a,b) for a in range(na) for b in range(a,nb)]).T; N=np.where(A==B,0.5,1/np.sqrt(2)); PAR=par[A]*par[B]
U=1/np.sqrt((x[:,None]-x[None,:])**2+1)
def two(I):   # symmetrised matrix of the repulsion on the configurations I
    a,b,nn=A[I],B[I],N[I]; W=np.zeros((len(I),len(I)))
    rho=(phi[:,:na,None]*phi[:,None,:]).reshape(n,-1); V=U@rho      # potentials of phi_a phi_d
    for i in range(len(I)):
        dirv=V[:,a[i]*nb+a]; W[i]=((phi[:,b[i],None]*phi[:,b])*dirv).sum(0)       # (a c | b d)
        W[i]+=((phi[:,b[i],None]*phi[:,a])*V[:,a[i]*nb+b]).sum(0)                  # (a d | b c)
    return 2*nn[:,None]*nn[None,:]*W
def one(M,I,J):
    a,b,c,dd=A[I],B[I],A[J],B[J]; e=lambda p,q:(p[:,None]==q[None,:])
    return 2*N[I][:,None]*N[J][None,:]*(M[np.ix_(a,c)]*e(b,dd)+M[np.ix_(b,dd)]*e(a,c)+M[np.ix_(a,dd)]*e(b,c)+M[np.ix_(b,c)]*e(a,dd))
def box(Q,I): a,b=A[I],B[I]; return 2*N[I][:,None]*N[I][None,:]*(Q[np.ix_(a,a)]*Q[np.ix_(b,b)]+Q[np.ix_(a,b)]*Q[np.ix_(b,a)])
Ie,Io=np.where(PAR>0)[0],np.where(PAR<0)[0]; Ecut=float(os.environ.get('ECUT','2.6'))
ev=[];vec=[]
for I in (Ie,Io):
    H=two(I)+np.diag(eps[A[I]]+eps[B[I]]); w,u=np.linalg.eigh(H); k=(w<ev[0][0]+Ecut).sum() if ev else (w<w[0]+Ecut).sum(); ev.append(w[:k]); vec.append(u[:,:k].copy()); mem()
E=np.r_[ev[0],ev[1]]; E0=ev[0][0]; ne,no=len(ev[0]),len(ev[1]); nel=ne+no; ip=eps[0]-E0
Dm=phi.T@Dx@phi; Xeo=vec[0].T@one(Dm,Ie,Io)@vec[1]; X=np.zeros((nel,nel)); X[:ne,ne:]=Xeo; X[ne:,:ne]=Xeo.T   # odd states times i: p1+p2 real symmetric
def outside(R):
    Q=(phi*(abs(x)<R)[:,None]).T@phi; F=np.eye(nel); F[:ne,:ne]-=vec[0].T@box(Q,Ie)@vec[0]; F[ne:,ne:]-=vec[1].T@box(Q,Io)@vec[1]; return F
print('CHECK 1D helium: E0=%.4f (literature -2.238), ion %s, I=%.4f, double threshold %.4f, states %d+%d, mem %.0f'%(E0,np.round(eps[:4],4),ip,-E0,ne,no,mem()),flush=True)
RR=float(os.environ.get('RR','15')); FR=outside(RR)
class Field:
    def __init__(s,w0,sig,J,Nmax):
        s.w=w0+sig*np.linspace(-2.6,2.6,J); s.dw=s.w[1]-s.w[0]; nrm=(np.exp(-(s.w-w0)**2/(2*sig**2))**2).sum()*s.dw
        s.f=lambda o:np.where(abs(o-w0)<=2.6*sig+s.dw/2,np.exp(-(o-w0)**2/(2*sig**2)),0)/np.sqrt(nrm); s.fj=np.sqrt(s.dw)*s.f(s.w); s.J=J
        occ=[o for k in range(Nmax+1) for o in itertools.combinations_with_replacement(range(J),k)]; ix={o:i for i,o in enumerate(occ)}; s.nph=np.array([len(o) for o in occ]); s.ef=np.array([s.w[list(o)].sum() for o in occ]); s.F=len(occ)
        r,c,m,val=[],[],[],[]
        for o in occ:
            if len(o)<Nmax:
                for j in range(J): q=tuple(sorted(o+(j,))); r.append(ix[q]); c.append(ix[o]); m.append(j); val.append(math.sqrt(q.count(j)))
        s.r,s.c,s.m,s.v=map(np.array,(r,c,m,val))
    def cr(s,z): return sp.csr_matrix((s.v*np.asarray(z)[s.m],(s.r,s.c)),shape=(s.F,s.F))
def run(w0,sig,g,M,J=9,extra=2,T=24.,lines=False,Rlist=()):
    Fd=Field(w0,sig,J,M+extra); C=Fd.cr(np.sqrt(Fd.dw)*np.ones(J)); S=(C+C.T).tocsr(); D=(E-E0)[None,:]+Fd.ef[:,None]
    def Hm(p): return D*p+g*(S@(p.real@X)+(1j*(S@(p.imag@X)) if np.iscomplexobj(p) else 0))
    if g>0:
        shp=(Fd.F,nel); v0=np.zeros(shp); v0[0,0]=1
        w,u=sl.eigsh(sl.LinearOperator((Fd.F*nel,)*2,matvec=lambda z:Hm(z.reshape(shp)).ravel(),dtype=float),k=1,which='SA',v0=v0.ravel(),tol=1e-9,ncv=12); G=u[:,0].reshape(shp); eg=w[0]
    ad=Fd.cr(Fd.fj*np.exp(1j*Fd.w*T)); psi=G.astype(complex)
    for i in range(M): psi=ad@psi/np.sqrt(i+1)
    nin=np.linalg.norm(psi)
    lo=eg-0.3-(M>9); hi=D.max()+0.3+2*g*abs(X).sum(1).max()*0; hi+=2*g*np.sqrt((M+extra)*J*Fd.dw)*np.linalg.norm(X,2); lo-=0.0
    ce,rd=(hi+lo)/2,(hi-lo)/2; tt=2*T; z=rd*tt; K=int(z+12*z**(1/3)+20); f=lambda p:(Hm(p)-ce*p)/rd
    a,b=psi,f(psi); out=jv(0,z)*a+2*(-1j)*jv(1,z)*b
    for k in range(2,K): a,b=b,2*f(b)-a; out+=2*(-1j)**k*jv(k,z)*b
    dens=out; Po=((dens.conj()@FR)*dens).sum().real; bg=((G@FR)*G).sum()
    amp2=4*np.pi**2*g*g*Fd.f(E-E0)**2*X[:,0]**2; P1=amp2[E>eps[0]].sum()
    de=(E-E0)[:,None]-Fd.w[None,:]; ker=2*T*np.sinc(de*T/np.pi); amp=-1j*g*X[:,0]*(ker@(np.sqrt(Fd.dw)*Fd.fj)); P1T=((amp*np.exp(-1j*(E-E0)*T)).conj()@FR@(amp*np.exp(-1j*(E-E0)*T))).real
    print('w0-I=%+.3f M=%d g=%.4f  P_out/g2=%.5f  [background %.1e] golden rule M*P1/g2=%.5f  lowest order at time T %.5f | norm in %.5f out/in-1 %.0e Fock %d mem %.0f'%(w0-ip,M,g,Po/g**2,bg/g**2,M*P1/g**2,M*P1T/g**2,nin,np.linalg.norm(out)/nin-1,Fd.F,mem()),flush=True)
    if lines:
        big=np.zeros((Fd.F,len(A)),complex); big[:,Ie]=out[:,:ne]@vec[0].T; big[:,Io]=1j*(out[:,ne:]@vec[1].T)
        mk=np.clip((abs(x)-12)/10,0,1); mk=np.sin(np.pi*mk/2)**2; tail=-1/np.sqrt(x*x+1)
        for k in range(3):
            gk=np.zeros((Fd.F,nb),complex)
            for i in np.where((A==k)|(B==k))[0]:
                if A[i]==k: gk[:,B[i]]+=N[i]*big[:,i]
                if B[i]==k: gk[:,A[i]]+=N[i]*big[:,i]
            y=(gk@phi.T)*mk; wt=(abs(y)**2).sum(); ke=np.einsum('ij,ij->',y.conj(),y@T1).real/wt/1; pe=(abs(y)**2@tail).sum()/wt
            print('   line k=%d weight/g2 %.4f  <kin> %.4f  <kin+tail> %.4f   E-(E_k-E_0)=%.4f'%(k,2*wt/g**2,ke/1,ke+pe,w0-(eps[k]-E0)),flush=True)
    return Po,P1
if __name__=='__main__':
    for s in sys.argv[1:]:
        guard.check(); q=s.split(','); run(ip+float(q[0]),float(q[1]),float(q[2]),int(q[3]),J=int(q[4]),extra=int(q[5]),T=float(q[6]),lines='L' in q)
    print('RESULT b2 done   memory %.0f MB'%mem())
