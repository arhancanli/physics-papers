"""figure.py branches|flow OUTPUT.pdf : figures of the paper, evaluated in double precision. Illustrations, not a part of the proof.
branches: from logs/branches.log ; flow: the stored fields u0 and q of data/fold.npz."""
import sys,os,re;H=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,H+'/check')
import numpy as np
import matplotlib;matplotlib.use('pdf');import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':8,'font.family':'serif','mathtext.fontset':'cm','axes.linewidth':.6,'pdf.fonttype':42})
def branches(out):
    from scipy.interpolate import CubicSpline
    t=open(H+'/../logs/branches.log').read();f=re.search(r"FOLD n \d+: R\* (\S+) at s\* (\S+), R\" (\S+)",t);Rs,ss,R2=map(float,f.groups());u=float(re.search(r's 0\.000000 R \S+ .*?\|u\| (\S+)',t).group(1));P=np.array([list(map(float,m)) for m in re.findall(r'POINT side [+-]\d s (\S+) Re (\S+) drag (\S+)',t)]);P=np.vstack([P,[ss,Rs,1+u*u/2]]);P=P[np.argsort(P[:,0])];g=np.linspace(P[0,0],P[-1,0],600);Re,D=[CubicSpline(P[:,0],P[:,i])(g) for i in (1,2)];low=g>ss
    fig,ax=plt.subplots(1,2,figsize=(6.4,2.7),gridspec_kw=dict(width_ratios=[1.25,1],wspace=.32))
    a=ax[0];a.plot(Re[low],D[low],'k-',lw=1.1);a.plot(Re[~low],D[~low],'k--',lw=1.1);a.plot(P[:,1],P[:,2],'k.',ms=3);a.plot([Rs],[1+u*u/2],'o',mfc='w',mec='k',ms=6,zorder=5);a.axvline(Rs,color='.7',lw=.6,zorder=0);b=re.search(r'BRANCH sign \+1 Re 250: .*? drag (\S+)',t);a.plot([250],[float(b.group(1))],'s',mfc='w',mec='k',ms=5,zorder=5)
    a.set_xlabel(r'Reynolds number $\mathit{Re}$');a.set_ylabel('shear stress at the walls / laminar value');a.set_xlim(214,262);a.annotate('fold (proved)',(Rs,1+u*u/2),(222,1.86),fontsize=8,arrowprops=dict(arrowstyle='-',lw=.5),va='center');a.annotate('proved in the companion paper',(250,float(b.group(1))),(221,1.46),fontsize=7.5,arrowprops=dict(arrowstyle='-',lw=.5));a.text(243,2.36,'upper branch',ha='right');a.text(238,1.70,'lower branch',ha='left');a.set_title('(a) the two solutions, floating point',fontsize=8.5);a.set_ylim(1.4,2.6)
    a=ax[1];s=np.linspace(-2.25e-5,2.25e-5,201);a.plot(s*1e5,R2/2*s**2*1e8,'k-',lw=1.1);a.axhline(3.7,color='.5',lw=.6,ls=':');a.set_xlabel(r'arc parameter $10^{5}(s-s^*)$');a.set_ylabel(r'$10^{8}(\mathit{Re}-\mathit{Re}^*)$');a.set_title('(b) inside the proved neighbourhood',fontsize=8.5);a.text(0,3.95,'below this line two\nsolutions are proved',ha='center',fontsize=7);a.set_ylim(-.4,7);a.set_xlim(-2.4,2.4)
    fig.savefig(out,bbox_inches='tight',metadata={'CreationDate':None});print('RESULT figure branches: %d points, Re from %.4f to %.2f'%(len(P),P[:,1].min(),P[:,1].max()))
def flow(out):
    from core import load,prof,arb,fourier,al,ga,DATA
    small=lambda X:{k:v for k,v in X.items() if abs(v)>1e-6};C,M=[small(load(DATA+'fold.npz',k)[1]) for k in ('x','q')];J=max(k[3] for X in (C,M) for k in X);ny=61;ys=[arb(i)/30-1 for i in range(ny)];ys[0]=arb(-1)+arb(2)**-40;ys[-1]=arb(1)-arb(2)**-40;y=np.array([float(t.mid()) for t in ys]);F=prof(J,ys);LX,LZ=2*np.pi/al,2*np.pi/ga
    def field(X,lam,x,z,i):
        V,_=fourier(X,F[:,:,i],False,y[i] if lam else None);L,N=(V.shape[0]-1)//2,(V.shape[1]-1)//2;ex=np.exp(1j*al*np.outer(x,np.arange(-L,L+1)));ez=np.exp(1j*ga*np.outer(z,np.arange(-N,N+1)));return np.einsum('xp,zq,pqiy->ixzy',ex,ez,V,optimize=True).real
    z=np.linspace(0,LZ,121);x=np.linspace(0,LX,161);al_y=np.arange(ny);x0=np.array([LX/4]);mid=np.array([ny//2])
    def three(a,p,q,X,top): a.contour(p,q,X,[0],colors='k',linewidths=1.);a.contour(p,q,X,[top/2],colors='k',linewidths=.4);a.contour(p,q,X,[-top/2],colors='k',linewidths=.4,linestyles='dashed')
    fig,ax=plt.subplots(2,2,figsize=(6.4,4.5),gridspec_kw=dict(width_ratios=[1,1.75],wspace=.3,hspace=.5))
    for r,(X,lam,nm) in enumerate(((C,True,'flow at the fold'),(M,False,'direction $q$'))):
        A=field(X,lam,x0,z,al_y)[:,0];B=field(X,lam,x,z,mid)[0,:,:,0];top=1. if lam else max(abs(A[0]).max(),abs(B).max());lev=np.linspace(-top,top,17);S=np.hypot(A[1],A[2]).max();print('%s: largest |(v,w)| in the cross-section %.4f, largest |u| %.4f'%(nm,S,abs(A[0]).max()))
        a=ax[r,0];c=a.contourf(z,y,A[0].T,lev,cmap='RdBu_r',extend='both');three(a,z,y,A[0].T,top);q=slice(4,ny-3,6);p=slice(0,121,8);a.quiver(z[p],y[q],A[2][p][:,q].T,A[1][p][:,q].T,scale=S*13,width=.005,color='k');a.set_xlabel('$z$');a.set_ylabel('$y$');a.set_aspect('equal');a.set_title('(%s) %s, $x=L_x/4$'%('ac'[r],nm),fontsize=8.5);a.set_yticks([-1,0,1]);a.set_ylim(-1,1)
        a=ax[r,1];a.contourf(x,z,B.T,lev,cmap='RdBu_r',extend='both');three(a,x,z,B.T,top);a.set_xlabel('$x$');a.set_ylabel('$z$');a.set_aspect('equal');a.set_title('(%s) %s, $y=0$'%('bd'[r],nm),fontsize=8.5);k=fig.colorbar(c,ax=a,fraction=.022,pad=.03);k.set_ticks([lev[0],0,lev[-1]],labels=['%.2g'%t for t in (lev[0],0,lev[-1])]);k.ax.tick_params(labelsize=7);k.ax.set_title('$W_1$' if lam else '$q_1$',fontsize=8)
    fig.savefig(out,bbox_inches='tight',metadata={'CreationDate':None});print('RESULT figure flow')
dict(branches=branches,flow=flow)[sys.argv[1]](sys.argv[2])
