# Section 5.2: inequality (5.9) before the constants are dropped, on the 3x3 torus, D = projector on the ground state of H(theta), all traces exact.
# control: the overlap multiplied by 1.1.
import os, sys
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(k,'1')
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.sparse as sp
from stiffness_differences import Sys, lattice, low
L,d=3,2; S,ix,nb=lattice(L,d); V=9; mom=2*np.pi*S/L; mom=np.where(mom>np.pi,mom-2*np.pi,mom); ph=np.exp(1j*mom@S.T)/np.sqrt(V)   # a_p=sum conj(ph) a_x
def ham(s,U,t):
    K=sum((np.exp(1j*t*(j==0))*s.mat(*s.hop(nb[j][x],x)) for j in (0,1) for x in range(V)),start=sp.csr_matrix((s.D,)*2)); return (sp.diags(.5*U*(s.n*(s.n-1)).sum(1).astype(float))-K-K.getH()).tocsr()
def ann(s,s1,x):   # a_x : N -> N-1
    j=np.nonzero(s.n[:,x]>0)[0]; n=s.n[j].copy(); n[:,x]-=1; i=np.searchsorted(s1.k,n@s1.p); return sp.csr_matrix((np.sqrt(s.n[j,x].astype(float)),(i,j)),shape=(s1.D,s.D))
bad=ctl=cases=0; tight=0; ferr=0; gmin=9
for N in (2,4,5):
    s,sm,sp_=Sys(V,N),Sys(V,N-1),Sys(V,N+1); am=[ann(s,sm,x) for x in range(V)]; ap=[ann(sp_,s,x) for x in range(V)]
    for U in (.5,3.,12.):
        E0=low(ham(s,U,0.))[0]
        for th in (1e-3,.05,.3,1.,2.):
            t=th/L; H=ham(s,U,t); E,f=low(H); DE=E-E0; Hm,Hp=ham(sm,U,t),ham(sp_,U,t)
            amf=np.array([am[x]@f for x in range(V)]); apf=np.array([ap[x].T@f for x in range(V)])    # a_x f , a_x^* f
            aq=ph.conj()@amf; aqd=ph@apf                                                               # a_p f , a_p^* f
            a=(abs(aq)**2).sum(1); g1=amf.conj()@amf.T                                                  # g1[x,y]=<a_x^* a_y>
            em=np.array([np.vdot(v,Hm@v).real for v in aq]); ep=np.array([np.vdot(v,Hp@v).real for v in aqd])
            hb=[4*np.real(np.exp(1j*t*(j==0))*g1[nb[j][0],0]) for j in (0,1)]; gmin=min(gmin,min(hb)/4+DE/(4*V))
            gq=lambda x,p:np.vdot(apf[x],aqd[p])      # <a_x a_p^*>
            gm=lambda x,p:np.vdot(amf[x],aq[p])       # <a_x^* a_p>
            for q in range(1,V):
                mq=ix[tuple((-S[q])%L)]; e_=2*(1-np.cos(mom[q])).sum(); tj=np.sin(mom[q]/2); tj=tj/np.linalg.norm(tj)
                pairs=[(q,0),(0,mq),(mq,0),(0,q)]     # X=a_{1,r}^* a_{2,p}
                n=np.array([(a[r]+1)*a[p] for r,p in pairs]); eX=np.array([ep[r]*a[p]+(a[r]+1)*em[p]-2*E0*(a[r]+1)*a[p] for r,p in pairs])
                ov=np.zeros((4,d,V),complex)
                for i,(r,p) in enumerate(pairs):
                    for j in (0,1):
                        A=t*(j==0)
                        for x in range(V):
                            y=nb[j][x]; ov[i,j,x]=1j*np.exp(1j*A)*gq(x,r)*gm(y,p)-1j*np.exp(-1j*A)*gq(y,r)*gm(x,p)
                            k=mom[r]-mom[p]; ref=2/V*np.exp(1j*(k@S[x]+k[j]/2))*np.sin((mom[p]+k/2)[j]-A)*n[i]
                            ferr=max(ferr,abs(ov[i,j,x]-ref))
                ph_=np.array([[tj[j]*np.cos(mom[q]@S[x]+mom[q][j]/2) for x in range(V)] for j in (0,1)])
                l=np.array([(ph_*ov[i]).sum() for i in range(4)])
                for nu in 10.**np.arange(-6,.1,.5):
                    z=2*DE/nu+nu; eta=l.conj()/(eX+z*n); eta/=np.sqrt(2*(abs(eta)**2*n).sum())        # factor 2: the exchanged vectors
                    eY=2*(abs(eta)**2*eX).sum(); wY=2*np.einsum('i,ijx->jx',eta,ov)
                    for g in 10.**np.arange(-2,1.6,.1):
                        phi=np.sqrt(nu)*g*ph_; pos=2*DE+nu*eY+sum(((1-np.cos(phi[j]))*hb[j]).sum() for j in (0,1))+2*d*N*nu**2*g*g; neg=2*np.sqrt(nu)*(np.sin(phi)*wY.real).sum()
                        cases+=1; bad+=neg>pos*(1+1e-9)+1e-11; ctl+=1.1*neg>pos+1e-9; tight=max(tight,neg/pos)
if 'control' in sys.argv[1:]: print('REFUSED' if ctl else 'CONTROL ACCEPTED','overlap times 1.1: violated in %d of %d cases'%(ctl,cases)); sys.exit(1 if ctl else 0)
ok=bad==0 and ferr<1e-10 and gmin>=0
print('RESULT infrared_twist',('' if ok else 'FAILED ')+'%d inequalities, violated %d, largest ratio %.4f, error of formula (5.10) %.1e, least G_j+DE/(4V) %.4f'%(cases,bad,tight,ferr,gmin)); sys.exit(not ok)
