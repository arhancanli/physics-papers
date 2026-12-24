"""figure.py OUTPUT.pdf : the two stored fields, evaluated in double precision from data/solution.npz and data/modes.npz. An illustration, not a part of the proof."""
import sys,os;H=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,H+'/check')
import numpy as np
from core import *
import matplotlib;matplotlib.use('pdf');import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':8,'font.family':'serif','mathtext.fontset':'cm','axes.linewidth':.6,'pdf.fonttype':42})
_,C=load(DATA+'solution.npz');d=np.load(DATA+'modes.npz');M={}
for k in d.files:
    if k!='mu':
        ty,l,n=map(int,k.split('_'))
        for m,v in zip(d[k][0].astype(int),d[k][1]):
            if v!=0: M[(ty,l,n,int(m)+2-ty)]=float(v)
small=lambda X:{k:v for k,v in X.items() if abs(v)>1e-7}
C,M=small(C),small(M);J=max(k[3] for X in (C,M) for k in X);ny=61;ys=[arb(i)/30-1 for i in range(ny)];ys[0]=arb(-1)+arb(2)**-40;ys[-1]=arb(1)-arb(2)**-40;y=np.array([float(t.mid()) for t in ys]);F=prof(J,ys);LX,LZ=2*np.pi/al,2*np.pi/ga
def field(X,lam,x,z,i):      # velocity components at the points x (array), z (array), wall-normal indices i
    V,_=fourier(X,F[:,:,i],False,y[i] if lam else None);L,N=(V.shape[0]-1)//2,(V.shape[1]-1)//2;ex=np.exp(1j*al*np.outer(x,np.arange(-L,L+1)));ez=np.exp(1j*ga*np.outer(z,np.arange(-N,N+1)));return np.einsum('xp,zq,pqiy->ixzy',ex,ez,V,optimize=True).real
z=np.linspace(0,LZ,121);x=np.linspace(0,LX,161);al_y=np.arange(ny);x0=np.array([LX/4]);mid=np.array([ny//2])
def three(a,p,q,X,top): a.contour(p,q,X,[0],colors='k',linewidths=1.);a.contour(p,q,X,[top/2],colors='k',linewidths=.4);a.contour(p,q,X,[-top/2],colors='k',linewidths=.4,linestyles='dashed')
fig,ax=plt.subplots(2,2,figsize=(6.4,4.5),gridspec_kw=dict(width_ratios=[1,1.75],wspace=.3,hspace=.5),constrained_layout=False)
for r,(X,lam,nm) in enumerate(((C,True,'steady flow'),(M,False,'growing mode'))):
    A=field(X,lam,x0,z,al_y)[:,0];B=field(X,lam,x,z,mid)[0,:,:,0];top=1. if lam else max(abs(A[0]).max(),abs(B).max());lev=np.linspace(-top,top,17);S=np.hypot(A[1],A[2]).max();print('%s: largest |(v,w)| in the cross-section %.4f, largest |u| %.4f, midplane u from %.4f to %.4f, largest |v|,|w| %.4f %.4f'%(nm,S,abs(A[0]).max(),B.min(),B.max(),abs(A[1]).max(),abs(A[2]).max()))
    a=ax[r,0];c=a.contourf(z,y,A[0].T,lev,cmap='RdBu_r',extend='both');three(a,z,y,A[0].T,top);q=slice(4,ny-3,6);p=slice(0,121,8);a.quiver(z[p],y[q],A[2][p][:,q].T,A[1][p][:,q].T,scale=S*13,width=.005,color='k');a.set_xlabel('$z$');a.set_ylabel('$y$');a.set_aspect('equal');a.set_title('(%s) %s, $x=L_x/4$'%('ac'[r],nm),fontsize=8.5);a.set_yticks([-1,0,1]);a.set_ylim(-1,1)
    a=ax[r,1];a.contourf(x,z,B.T,lev,cmap='RdBu_r',extend='both');three(a,x,z,B.T,top);a.set_xlabel('$x$');a.set_ylabel('$z$');a.set_aspect('equal');a.set_title('(%s) %s, $y=0$'%('bd'[r],nm),fontsize=8.5);k=fig.colorbar(c,ax=a,fraction=.022,pad=.03);k.set_ticks([lev[0],0,lev[-1]],labels=['%.2g'%t for t in (lev[0],0,lev[-1])]);k.ax.tick_params(labelsize=7);k.ax.set_title('$W_1$' if lam else r'$\varphi_1$',fontsize=8)
fig.savefig(sys.argv[1],bbox_inches='tight',metadata={'CreationDate':None});print('RESULT figure written, largest index %d, %.0f MB'%(J,mem()))
