# Two coupled blocks (II), t = U/8, 4096 states, double precision: broken pairs after the dressing, the kernel part of the slot operator.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from six_constants import *
from scipy.linalg import expm, eigh as seigh
t,ell=.125,4.; D=blk(t); S=slot(t,ell); E,A=D['E'],D['A']; par=np.where(D['odd']==1,-1.,1.); im,ip=D['im'],D['ip']
N=np.array([n[0] for n in D['NN']]); Sz=np.array([n[1] for n in D['NN']])
NN=(N[:,None]+N[None,:]).ravel(); SS=(Sz[:,None]+Sz[None,:]).ravel()
def op(X,Y): return np.kron(X,Y)
L=[(X.T*par[None,:],X) for X in A]+[(-(X*par[None,:]),X.T) for X in A]
phi=.7
def restrict(M,i,j): return M[np.ix_(i,j)]
def Tfull(I,J):  # T_b between index sets, field phase phi
    R=0
    for k,(X,Y) in enumerate(L):
        ph=np.exp(1j*phi/2*(1 if k<2 else -1)); a,b=I//64,I%64; c,d=J//64,J%64; R=R+ph*X[np.ix_(a,c)]*Y[np.ix_(b,d)]
    return R
I6=np.where((NN==6)&(abs(SS)<1e-9))[0]; k0=(E[:,None]+E[None,:]).ravel()[I6]; T=Tfull(I6,I6); T=(T+T.conj().T)/2
ker=np.zeros(64,bool); ker[[im,ip]]=True; Px=ker[I6//64]; Py=ker[I6%64]; Pb=Px&Py; Od=D['odd'][I6//64]==1; Ev=~Px&~Od
Y=np.zeros_like(T); Y[~Pb]=-(T[~Pb]/np.maximum(k0[~Pb],1e-9)[:,None]); Y[:,~Pb]=0; W=Y-Y.conj().T
print('||T||=%.4f ||y||=%.4f (table y=%.4f)'%(norm(T,2),norm(Y,2),D['y']))
for lam in (1e-3,3e-3,1e-2):
    H=np.diag(k0)+lam*T; e,v=seigh(H,subset_by_index=[0,1]); psi=v[:,0]; ps=expm(-lam*W)@psi
    # bound with one bond only: r_e <= 2 lam^2 nE/ge.., r_o <= higher order
    print('lam=%.0e  |O psi~|=%.2e |E psi~|=%.2e  (undressed |Q psi|=%.2e)  one-bond bound for E: 2 lam^2 nE/ge=%.2e; splitting E1-E0=%.3e  lam^2 J0=%.3e'%(lam,norm(ps[Od]),norm(ps[Ev]),norm(psi[~Px]),2*lam**2*D['nE']/D['ge'],e[1]-e[0],lam**2*D['J0']))
# slot operator for the pair annihilator at x, sectors N=6 -> N=4
I4=np.where((NN==4)&(abs(SS)<1e-9))[0]; I5=[np.where((NN==5)&(abs(SS-s)<1e-9))[0] for s in (.5,-.5)]
def ann(s,I,J): a,b=I//64,I%64; c,d=J//64,J%64; return A[s][np.ix_(a,c)]*(b[:,None]==d[None,:])
def Hs(I,lam): T=Tfull(I,I); return np.diag((E[:,None]+E[None,:]).ravel()[I])+lam*(T+T.conj().T)/2
def dressed(lam,ng=20):
    x,w0=np.polynomial.legendre.leggauss(ng); R=0; e6,v6=seigh(Hs(I6,lam)); e4,v4=seigh(Hs(I4,lam))
    def W_(I):
        T=Tfull(I,I); T=(T+T.conj().T)/2; k=(E[:,None]+E[None,:]).ravel()[I]; P=ker[I//64]&ker[I%64]; Y=np.zeros_like(T); Y[~P]=-(T[~P]/np.maximum(k[~P],1e-9)[:,None]); Y[:,~P]=0; return Y-Y.conj().T,P
    W6,P6=W_(I6); W4,P4=W_(I4); U6=expm(lam*W6)[:,P6]; U4=expm(lam*W4)[:,P4]; R=0
    for mid,(s1,s2,sg) in ((I5[0],(0,1,1)),(I5[1],(1,0,-1))):   # a_s1(t) a_s2(t'): a_d raises Sz by 1/2
        e5,v5=seigh(Hs(mid,lam)); a1=v4.conj().T@ann(s1,I4,mid)@v5; a2=v5.conj().T@ann(s2,mid,I6)@v6
        F=np.zeros((len(I4),len(I6)),complex); a1L=U4.conj().T@v4; a2R=v6.conj().T@U6; F=0
        for i in range(ng):
            tt=x[i]*ell/2; tp=-ell/2+(tt+ell/2)*(x+1)/2; wp=w0*(tt+ell/2)/2; r=rho(D,tt-tp)
            for j in range(ng):
                F=F+w0[i]*ell/2*wp[j]*r[j]*((a1L*np.exp(tt*e4)[None,:])@a1*np.exp(-(tt-tp[j])*e5)[None,:])@(a2*np.exp(-tp[j]*e6)[None,:])@a2R
        R=R+sg*F
    return R/(S['kap']/2)
D0=dressed(0.)
for lam in (1e-3,3e-3): Dl=dressed(lam); print('lam=%.0e PP part of dressed slot operator minus S^-: %.3e ; bound per bond (pp2/6)/lam^2=%.3e, actual/lam^2=%.3e'%(lam,norm(Dl-D0,2),(S['d2pp']/(S['kap']/2)+S['d'][1]/(S['kap']/2)*2*D['y']+S['n0']*3*(2*D['y'])**2)/6,norm(Dl-D0,2)/lam**2), 'norm S-:%.6f'%norm(D0,2))
print('RESULT six_two_blocks done')
