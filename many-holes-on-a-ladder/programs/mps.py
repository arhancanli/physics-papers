"""Upper bounds: two-site matrix product optimisation for an OPEN two-leg t-J ladder, rungs as sites (floating point).
Energy relative to the magnet: E_o(l,m)-l*e0; joined open pieces give E_ring <= sum of pieces + cut terms (<0)."""
import sys; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__))); from tjw import *
LAB=np.stack([NHR,SZR,PR],1)
def mpo(par):
    hr,xr,hl,xl=models(*par); A=(hl+xl).reshape(9,9,9,9).transpose(0,2,1,3).reshape(81,81); u,s,v=np.linalg.svd(A); r=(s>1e-10).sum(); w=r+2
    W=np.zeros((w,9,w,9)); I=np.eye(9); W[0,:,0,:]=I; W[w-1,:,w-1,:]=I; W[w-1,:,0,:]=hr+xr   # [left,out,right,in]
    for i in range(r): W[w-1,:,i+1,:]=u[:,i].reshape(9,9)*s[i]; W[i+1,:,0,:]=v[i].reshape(9,9)
    W[abs(W)<1e-13]=0; return W,w
def run(par,l,hp,Ds,out=None,seed=None,tmax=1e9,quiet=True):
    """hp: rungs that start empty (two holes each)"""
    W,w=mpo(par); t0=time.time()
    # csr forms: left step maps (w_left,in)->(out,w_right); right step maps (in,w_right)->(w_left,out)
    WL=sp.csr_matrix(W.transpose(1,2,0,3).reshape(9*w,w*9)); WR=sp.csr_matrix(W.transpose(0,1,3,2).reshape(w*9,9*w))
    M=[];labs=[np.zeros((1,3),int)]
    for i in range(l):
        a=np.zeros((1,9,1)); q=0 if i in hp else 5; a[0,q,0]=1; M.append(a); labs.append((labs[-1]+LAB[q])%np.array([10**6,10**6,2])+0)
    def addl(a,b): r=a[:,None,:]+b[None,:,:]; r[...,2]%=2; return r.reshape(-1,3)
    def stepL(E,a): # E (Dbra,w,Dket)
        x=np.tensordot(E,a,(2,0)); D1,_,_,D2=x.shape; x=x.transpose(1,2,0,3).reshape(w*9,-1); x=(WL@x).reshape(9,w,D1,D2)
        return np.tensordot(a,x,((0,1),(2,0)))
    def stepR(E,a):
        x=np.tensordot(a,E,(2,2)); D1,_,D2,_=x.shape; x=x.transpose(1,3,0,2).reshape(9*w,-1); x=(WR@x).reshape(w,9,D1,D2)
        return np.tensordot(x,a,((1,3),(1,2))).transpose(2,0,1)
    Le=[None]*(l+1);Re=[None]*(l+1);e=np.zeros((1,w,1));e[0,w-1,0]=1;Le[0]=e;e=np.zeros((1,w,1));e[0,0,0]=1;Re[l]=e
    for i in range(l-1,1,-1): Re[i]=stepR(Re[i+1],M[i])
    def heff(i,x):
        a,b=x.shape[0],x.shape[3]; y=np.tensordot(Le[i],x,(2,0)); A=y.shape[0]; y=y.transpose(1,2,0,3,4).reshape(w*9,-1); y=(WL@y).reshape(9,w,A,9,b)
        y=y.transpose(1,3,0,2,4).reshape(w*9,-1); y=(WL@y).reshape(9,w,9*A,b) # out2,w,out1*A,b
        y=np.tensordot(y,Re[i+2],((1,3),(1,2))).reshape(9,9,A,-1); return y.transpose(2,1,0,3)
    def local(i,x,nk):
        V=[x/np.linalg.norm(x)];al=[];be=[]
        for j in range(nk):
            y=heff(i,V[-1]);al.append((y*V[-1]).sum());y=y-al[-1]*V[-1]-(be[-1]*V[-2] if j else 0);n=np.linalg.norm(y)
            if n<1e-9 or j==nk-1: break
            be.append(n);V.append(y/n)
        ww,u=np.linalg.eigh(np.diag(al)+np.diag(be[:len(al)-1],1)+np.diag(be[:len(al)-1],-1)); return ww[0],sum(c*v for c,v in zip(u[:,0],V))
    E=None
    for D in Ds:
        tr=0
        for dr in (1,-1):
            for i in (range(l-1) if dr==1 else range(l-2,-1,-1)):
                x=np.tensordot(M[i],M[i+1],(2,0)); E,x=local(i,x,4 if D>20 else 3); a,_,_,b=x.shape
                ql=addl(labs[i],LAB); qt=labs[i+2]; qr=qt[None,:,:]-LAB[:,None,:]; qr[...,2]%=2; qr=qr.reshape(-1,3); m=x.reshape(a*9,9*b)
                kl=ql@np.array([40000,20,1])+10**4*0; kr=qr@np.array([40000,20,1]); U=[];S=[];Vt=[];Q=[]
                for c in np.intersect1d(kl,kr):
                    I,J=np.nonzero(kl==c)[0],np.nonzero(kr==c)[0]; u,s,v=np.linalg.svd(m[np.ix_(I,J)],full_matrices=False)
                    for z in range(len(s)):
                        if s[z]>1e-9: U.append((I,u[:,z]));S.append(s[z]);Vt.append((J,v[z]));Q.append(ql[I[0]])
                o=np.argsort(S)[::-1]; tr=max(tr,sum(S[z]**2 for z in o[D:])); o=o[:D]; n=np.sqrt(sum(S[z]**2 for z in o)); A=np.zeros((a*9,len(o)));B=np.zeros((len(o),9*b))
                for j,z in enumerate(o): A[U[z][0],j]=U[z][1]*(1 if dr==1 else S[z]/n); B[j,Vt[z][0]]=Vt[z][1]*(S[z]/n if dr==1 else 1)
                M[i]=A.reshape(a,9,-1);M[i+1]=B.reshape(-1,9,b);labs[i+1]=np.array([Q[z] for z in o])
                if dr==1 and i<l-2: Le[i+1]=stepL(Le[i],M[i])
                if dr==-1 and i>0: Re[i+1]=stepR(Re[i+2],M[i+1])
            guard()
        if not quiet: print('  D',D,'E %.8f'%E,'cut weight %.1e'%tr,'t %.0f'%(time.time()-t0),flush=True)
        if time.time()-t0>tmax: break
    # final energy by full contraction (independent of the sweep)
    e=Le[0]
    for a in M: e=stepL(e,a)
    n=np.ones((1,1))
    for a in M: n=np.tensordot(np.tensordot(n,a,(1,0)),a,((0,1),(0,1))).T
    Ef=e[0,0,0]/n[0,0]
    nhol=[]; 
    if out: np.savez_compressed(out,par=np.array(par,float),E=Ef,**{'a%03d'%i:a.astype(np.float32) for i,a in enumerate(M)})
    return Ef,tr,M
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--par',type=float,nargs=4,default=[1,1,.4,.8]);a.add_argument('--l',type=int,nargs='+');a.add_argument('--m',type=int,nargs='+',help='pairs');a.add_argument('--D',type=int,nargs='+');a.add_argument('--out');a.add_argument('--big',action='store_true');a.add_argument('--tmax',type=float,default=1e9);o=a.parse_args()
    import tjw; tjw.BIG=o.big; e0=(Kappa(o.par,2,[4]).low(8)[0]-Kappa(o.par,2,[4]).low(6)[0])/2; print('e0 %.7f'%e0)
    for l in o.l:
        for m in o.m:
            t=time.time();hp=[int((j+.5)*l/m) for j in range(m)];E,tr,M=run(o.par,l,hp,o.D,out=o.out and o.out%(l,m),quiet=not o.big,tmax=o.tmax);X=E-l*e0
            print('l',l,'pairs',m,'E %.6f  E-l e0 %.6f'%(E,X),'per hole %.5f'%(X/max(2*m,1)),'discarded %.1e'%tr,'D',o.D[-1],'t %.0f peak %.0f'%(time.time()-t,peak()),flush=True)
