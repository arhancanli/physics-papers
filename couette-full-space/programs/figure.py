"""figure.py FOLDER : draws flow.pdf (the stored flow and the stored growing mode) and rates.pdf (growth rates read from logs/SPEC_*.log). Double precision; illustrations, not a part of the proof. Needs matplotlib."""
import sys,os,re;H=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,H+'/check')
from base import *
import matplotlib;matplotlib.use('pdf');import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':8,'font.family':'serif','mathtext.fontset':'cm','axes.linewidth':.6,'pdf.fonttype':42});OUT=sys.argv[1]
small=lambda X:{k:v for k,v in X.items() if abs(v)>1e-7}
C,M=small(SOL),small(field('eig_SSS.npz',0));J=max(k[3] for X in (C,M) for k in X);ny=61;ys=[arb(i)/30-1 for i in range(ny)];ys[0]=arb(-1)+arb(2)**-40;ys[-1]=arb(1)-arb(2)**-40;y=np.array([float(t.mid()) for t in ys]);F=prof(J,ys);LX,LZ=2*np.pi/al,2*np.pi/ga
def vals(X,lam,x,z,i):      # velocity components at the points x (array), z (array), wall-normal indices i
    V,_=fourier(X,F[:,:,i],False,y[i] if lam else None);L,N=(V.shape[0]-1)//2,(V.shape[1]-1)//2;ex=np.exp(1j*al*np.outer(x,np.arange(-L,L+1)));ez=np.exp(1j*ga*np.outer(z,np.arange(-N,N+1)));return np.einsum('xp,zq,pqiy->ixzy',ex,ez,V,optimize=True).real
z=np.linspace(0,LZ,121);x=np.linspace(0,LX,161);al_y=np.arange(ny);x0=np.array([LX/4]);mid=np.array([ny//2])
def three(a,p,q,X,top): a.contour(p,q,X,[0],colors='k',linewidths=1.);a.contour(p,q,X,[top/2],colors='k',linewidths=.4);a.contour(p,q,X,[-top/2],colors='k',linewidths=.4,linestyles='dashed')
fig,ax=plt.subplots(2,2,figsize=(6.6,5.),gridspec_kw=dict(width_ratios=[1,1.55],wspace=.28,hspace=.42))
for r,(X,lam,nm) in enumerate(((C,True,'steady flow'),(M,False,'growing mode'))):
    A=vals(X,lam,x0,z,al_y)[:,0];B=vals(X,lam,x,z,mid)[0,:,:,0];top=1. if lam else max(abs(A[0]).max(),abs(B).max());lev=np.linspace(-top,top,17);S=np.hypot(A[1],A[2]).max();print('%s: longest arrow %.4f, largest |u| in the cross-section %.4f, midplane u from %.4f to %.4f'%(nm,S,abs(A[0]).max(),B.min(),B.max()))
    a=ax[r,0];c=a.contourf(z,y,A[0].T,lev,cmap='RdBu_r',extend='both');three(a,z,y,A[0].T,top);q=slice(4,ny-3,6);p=slice(0,121,8);a.quiver(z[p],y[q],A[2][p][:,q].T,A[1][p][:,q].T,scale=S*13,width=.005,color='k');a.set_xlabel('$z$');a.set_ylabel('$y$');a.set_aspect('equal');a.set_title('(%s) %s, $x=L_x/4$'%('ac'[r],nm),fontsize=8.5);a.set_yticks([-1,0,1]);a.set_ylim(-1,1)
    a=ax[r,1];a.contourf(x,z,B.T,lev,cmap='RdBu_r',extend='both');three(a,x,z,B.T,top);a.set_xlabel('$x$');a.set_ylabel('$z$');a.set_aspect('equal');a.set_title('(%s) %s, $y=0$'%('bd'[r],nm),fontsize=8.5);k=fig.colorbar(c,ax=a,fraction=.026,pad=.03);k.set_ticks([lev[0],0,lev[-1]],labels=['%.2g'%t for t in (lev[0],0,lev[-1])]);k.ax.tick_params(labelsize=7);k.ax.set_title('$W_1$' if lam else r'$\varphi_1$',fontsize=8)
fig.savefig(OUT+'/flow.pdf',bbox_inches='tight',metadata={'CreationDate':None});plt.close(fig)
fig,a=plt.subplots(figsize=(6.4,2.75));lim=-1/RE;a.axvspan(lim,.06,color='#dfe9f5',lw=0);a.axvline(lim,color='#3b6ea5',lw=.9);a.axhline(0,color='.6',lw=.4)
for c,m,col in (('SSS','o','#b2182b'),('AAS','s','#1b7837'),('ASA','^','#762a83'),('SAA','D','#d6810a')):
    t=[tuple(map(float,g)) for g in re.findall(r'growth ([-+]?[\d.]+)([-+][\d.]+)i',open(H+'/../logs/SPEC_%s.log'%c).read())];t+=[(p,-q) for p,q in t if q and (p,-q) not in t and all(abs(p-s)+abs(q+w)>1e-4 for s,w in t)]
    a.plot([p for p,_ in t],[q for _,q in t],m,ms=5.5 if c!='SAA' else 4.2,mfc='none' if c in('ASA',) else col,mec=col,mew=1.1,ls='',label='(%s,%s,%s)'%tuple(c))
a.set_xlim(-.15,.06);a.set_ylim(-.2,.26);a.set_xlabel('growth rate: real part');a.set_ylabel('imaginary part');a.text(.0565,.215,'proved: exactly these\nthree here',ha='right',va='center',fontsize=7.5,color='#24476b');a.annotate('$0.0458$',(.0458,0),(.0458,.045),ha='center',fontsize=8,arrowprops=dict(arrowstyle='-',lw=.5));a.annotate('$0$, twice',(0,0),(.0045,-.06),fontsize=8,arrowprops=dict(arrowstyle='-',lw=.5));a.annotate('$-1/170$',(lim,-.17),(-.045,-.172),fontsize=8,color='#3b6ea5',arrowprops=dict(arrowstyle='-',lw=.5,color='#3b6ea5'));a.legend(loc='upper left',fontsize=7.5,frameon=True,ncol=4,handletextpad=.2,columnspacing=.8)
fig.savefig(OUT+'/rates.pdf',bbox_inches='tight',metadata={'CreationDate':None});print('RESULT figures written, largest index %d, %.0f MB'%(J,mem()))
