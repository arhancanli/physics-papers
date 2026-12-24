"""Figure 2: python figure2.py MATRIX.npz invh A OUT.pdf   (MATRIX.npz: output of matrix_ball.py)"""
import numpy as np, sys
import matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':9,'font.family':'serif','mathtext.fontset':'cm','axes.linewidth':.7,'pdf.fonttype':42})
f=np.load(sys.argv[1]); ih=int(sys.argv[2]); A=int(sys.argv[3]); c=len(f['M'])//2; n=int(16*ih); M=np.abs(f['M'][c-n:c+n+1,c-n:c+n+1])*ih
om=0.8788859+0.1272045j; fig,ax=plt.subplots(1,2,figsize=(6.7,3.1)); a=ax[0]; L=2.1; w=np.angle(om)
a.plot([0,L],[0,0],'k-',lw=1); a.text(1.32,.07,'before',fontsize=8); th=.32; a.plot([0,L*np.cos(th)],[0,L*np.sin(th)],color='#b2182b',lw=1.6); a.text(.92,.86,r'turned path',color='#b2182b',fontsize=8,rotation=0)
for s in(1,-1): a.plot([0,s*L*np.cos(w)],[0,-s*L*np.sin(w)],color='#2166ac',lw=1.2,ls='--')
a.text(.12,-.5,r'resonances, $\nu_l>0$',color='#2166ac',fontsize=8); a.text(-2.05,.42,r'$\nu_l<0$',color='#2166ac',fontsize=8)
for k in range(4): z=np.exp(1j*np.pi*(2*k+1)/4); a.plot(z.real,z.imag,'kx',ms=5)
a.text(-.6,.9,r'$x^4=-1$',fontsize=8); a.set_xlim(-2.1,2.1); a.set_ylim(-1.35,1.35); a.set_aspect('equal'); a.set_title(r'(a) the plane of $x=L/(R_0v_0)$',fontsize=9); a.set_xlabel(r'Re $x$'); a.set_ylabel(r'Im $x$')
a=ax[1]; im=a.imshow(np.log10(M+1e-30),extent=[-16,16,-16,16],origin='lower',cmap='viridis',vmin=-6,vmax=0); a.set_xlabel(r'$\alpha$'); a.set_ylabel(r'$\beta$'); a.set_title(r'(b) size of the kernel $k(\beta,\alpha)$',fontsize=9); cb=fig.colorbar(im,ax=a,fraction=.046,pad=.03,ticks=[-6,-4,-2,0]); cb.ax.set_yticklabels([r'$10^{-6}$',r'$10^{-4}$',r'$10^{-2}$','1'],fontsize=7)
fig.tight_layout(w_pad=1.0); fig.savefig(sys.argv[4]); print('max',M.max())
