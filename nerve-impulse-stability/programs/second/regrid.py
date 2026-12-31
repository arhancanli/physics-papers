# new grid from the certified error terms of the last run (the grid is only an input of the proof)
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
from cert_count import *
def regrid(target,hmax=.2):
    b,p=loadcert(); n=b.n; lam=complex(CFG['lam']); B=np.linalg.inv(np.eye(n)+b.M(lam)); b.pre(CFG['lam']); k,q=b.kap(lam); k=k.real; q=abs(q); w,wl,wr=b.w0; o=np.zeros(n-1)
    cell=b.E(k,w,wl,wr)[1]; mi=(k*k*q*cell+b.K*w)/8*b.h**2; aB=np.abs(B); S1=np.zeros((n,n-1)); S2=np.zeros((n,n-1))
    for j in range(n-1):
        u=o.copy(); u[j]=1; S1[:,j]=q*b.E(k,*b.Wp(CFG['lam'],u,0.,0.))[0]; S2[:,j]=q*b.E(k,*b.Wp(CFG['lam'],q*b.E(k,u,0.,0.)[1],0.,0.))[0]
    S1=aB@S1; S2=aB@S2; t1=S1@mi; t2=S2@b.dw[0]; i=int(np.argmax(t1+t2)); print('influence parts: interpolation %.3f coefficients %.3f'%(t1[i],t2[i]))
    cost=(S1[i]*mi+S2[i]*b.dw[0])/b.h**3+1e-9; h0=cost**(-1/3); h0=np.exp(np.convolve(np.pad(np.log(h0),4,mode='edge'),np.ones(9)/9,'valid')); mid=(b.x[1:]+b.x[:-1])/2; xL,xN=b.x[0],b.x[-1]; g=np.linspace(xL,xN,40001); lo,hi=1e-6,100.
    for _ in range(60):
        s=np.sqrt(lo*hi); de=1/np.minimum(s*np.interp(g,mid,h0),hmax); m=np.trapezoid(de,g); lo,hi=(s,hi) if m>target else (lo,s)
    cum=np.concatenate([[0],np.cumsum((de[1:]+de[:-1])/2)]); x=np.round(np.interp(np.linspace(0,cum[-1],target+1),cum,g)*2**20)/2**20; print('new nodes',len(x),'h min %.5f'%np.diff(x).min()); np.save(D+'/data/grid_%s_new.npy'%PULSE,x)
if __name__=='__main__': regrid(int(sys.argv[1]))
