"""PROGRAM A for the upper bound: energy of a stored matrix product state on an open piece (rung basis, operator chain, from left to right),
density on the end rungs, and a lower bound of the energy per rung e of the infinite magnet from the ring of 10 rungs (positive matrix W, block of 5 rungs).
c = (E - J_leg/4 * sum_l n_l(last) n_l(first) - l * e_low)/(2m).  usage: uppera.py SRC state.npz ..."""
import sys; sys.path.insert(0,sys.argv[1]); from tjw import *; from mps import mpo
def elow(par,nb=5):
    hr,xr,hl,xl=models(*par);q=[9*i+j for i in range(5,9) for j in range(5,9)];B=xl[np.ix_(q,q)];r=xr[5:,5:];D=4**nb;I=np.eye
    A=sum(np.kron(np.kron(I(4**i),B),I(4**(nb-2-i))) for i in range(nb-1))+sum(np.kron(np.kron(I(4**i),r),I(4**(nb-1-i))) for i in range(nb))
    ops=[];
    for l in (0,1):
        sz_=SZ[l][5:,5:];P=SP[l][5:,5:]; ops+=[sz_,(P+P.T)/2,(P-P.T)/2]
    ops=[sp.csr_matrix(o) for o in ops];C_=[sp.kron(o,sp.identity(4**(nb-1)),format='csr') for o in ops]+[sp.kron(sp.identity(4**(nb-1)),o,format='csr') for o in ops]
    def G(M): 
        o=A@M; o=o+(A@M.T).T-par[2]*M   # four sites times 1/4
        for c in C_: o-=par[2]*(c@(c@M.T).T)
        return o
    # conjugate gradients for (G - mu) W = 1
    v=np.eye(D)/np.sqrt(D); W,E,_=None,None,None
    w,u=sl.eigsh(sl.LinearOperator((D*D,D*D),matvec=lambda x:G(x.reshape(D,D)).ravel(),dtype=float),1,which='SA',ncv=6,tol=1e-6,maxiter=400,v0=v.ravel());E=w[0];g=2e-5;mu=E-g
    psi=u[:,0].reshape(D,D);psi=(psi+psi.T)/2;psi*=np.sign(np.trace(psi));one=np.eye(D);W=psi*np.trace(psi)/g;R=one-(G(W)-mu*W);R=(R+R.T)/2;P=R.copy();rr=(R*R).sum()
    for it in range(200):
        Q=G(P)-mu*P;a=rr/(P*Q).sum();W+=a*P;R-=a*Q;n=(R*R).sum();
        if n<1e-6: break
        P=R+n/rr*P;rr=n
    W=(W+W.T)/2;W/=abs(W).max();Z=G(W)-mu*W;Z=(Z+Z.T)/2;s=1e-12*D
    np.linalg.cholesky(W-s*one);np.linalg.cholesky(Z-s*one);return mu/(2*nb),E/(2*nb),it
if __name__=='__main__':
    last=None
    for fn in sys.argv[2:]:
        d=np.load(fn,allow_pickle=False);par=[float(v) for v in d['par']];M=[d['a%03d'%i].astype(float) for i in range(sum(n[0]=='a' for n in d.files))];l=len(M)
        if par!=last: el,ef,it=elow(par);last=par;print('par',par,'e_low %.8f (ring of 10 rungs %.8f, %d steps)'%(el,ef,it))
        W,w=mpo(par);e=np.zeros((1,w,1));e[0,w-1,0]=1;n=np.ones((1,1));st=sp.csr_matrix(W.transpose(1,2,0,3).reshape(9*w,w*9))
        for i,a in enumerate(M):
            x=np.tensordot(e,a,(2,0));D1,_,_,D2=x.shape;x=(st@x.transpose(1,2,0,3).reshape(w*9,-1)).reshape(9,w,D1,D2);e=np.tensordot(a,x,((0,1),(2,0)))
            n=np.einsum('ab,asc->bsc',n,a,optimize=True);n=np.einsum('bsc,bsd->cd',n,a,optimize=True)
            if i==0: pf=None
        nrm=n[0,0];E=e[0,0,0]/nrm
        # right-normalised: needed for the error bound
        dev=max(abs(np.einsum('asc,bsc->ab',a,a)-np.eye(a.shape[0])).max() for a in M[1:])
        r1=M[0][0]@M[0][0].T;r1/=np.trace(r1);nf=[np.trace(NN[i]@r1) for i in (0,1)]
        g=np.ones((1,1))
        for a in M[:-1]: g=np.einsum('bsc,bsd->cd',np.einsum('ab,asc->bsc',g,a,optimize=True),a,optimize=True)
        rl=np.einsum('ab,as,bt->st',g,M[-1][:,:,0],M[-1][:,:,0]);rl/=np.trace(rl);nl=[np.trace(NN[i]@rl) for i in (0,1)]
        h=np.array([0]);tot=0
        nq=sum(1 for _ in [0]);cut=par[2]/4*sum(a*b for a,b in zip(nl,nf))
        m=int(fn.rsplit('_',1)[1].split('.')[0]);c=(E+1e-5-cut+1e-6-l*el)/(2*m) if m else 0
        print('%s l %d holes %d doping %.4f E %.7f cut gain %.5f right normal to %.1e  c <= %.6f'%(fn.split('/')[-1],l,2*m,m/l,E,cut,dev,c),'peak %.0f'%peak(),flush=True)
