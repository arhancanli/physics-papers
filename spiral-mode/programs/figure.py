import numpy as np, sys
import matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':9,'font.family':'serif','mathtext.fontset':'cm','axes.linewidth':.7,'pdf.fonttype':42})
f=np.load(sys.argv[1]); al=f['alpha']; A=f['A']; b=f['b']; om=complex(f['omega']); h=al[1]-al[0]; out=sys.argv[2]
r=np.linspace(np.log(.25),np.log(6),700); S=np.exp(1j*np.outer(r,al))@A*h      # R^{3/2} Sigma_1
rel=S*np.exp(-r/2)                                                              # Sigma_1 / (v0^2/2 pi G R), up to a factor
rel/=np.abs(rel).max()
fig,ax=plt.subplots(1,2,figsize=(6.7,3.35),gridspec_kw={'width_ratios':[1,1.02]})
X=np.linspace(-5.2,5.2,900); x,y=np.meshgrid(X,X); R=np.hypot(x,y); T=np.arctan2(y,x); lr=np.log(np.maximum(R,1e-3)); v=np.interp(lr,r,rel.real,left=0,right=0)+1j*np.interp(lr,r,rel.imag,left=0,right=0); Z=(v*np.exp(2j*T)).real
a=ax[0]; im=a.imshow(Z,extent=[-5.2,5.2,-5.2,5.2],origin='lower',cmap='RdBu_r',vmin=-1,vmax=1,interpolation='bilinear')
ph=np.linspace(0,2*np.pi,300)
for rad,ls in((1,'k:'),(2/om.real,'k--')): a.plot(rad*np.cos(ph),rad*np.sin(ph),ls,lw=.8)
a.annotate('',xy=(5.0*np.cos(1.05),5.0*np.sin(1.05)),xytext=(5.0*np.cos(.62),5.0*np.sin(.62)),arrowprops=dict(arrowstyle='->',lw=1,connectionstyle='arc3,rad=.18')); a.text(2.6,4.62,'rotation',fontsize=7.5)
a.set_xlabel(r'$x/R_0$'); a.set_ylabel(r'$y/R_0$'); a.set_xlim(-5.2,5.2); a.set_ylim(-5.2,5.2); a.set_title('(a) density of the mode',fontsize=9); cb=fig.colorbar(im,ax=ax[0],fraction=.046,pad=.03,ticks=[-1,0,1]); cb.ax.tick_params(labelsize=7)
e=np.abs(b)**2/ (np.abs(b/A)); e=np.abs(A)*np.abs(b); e/=e.sum()*h; a=ax[1]; i=(al>=-12)&(al<=20)
a.fill_between(al[i&(al<=0)],e[i&(al<=0)],color='#2166ac',alpha=.85,lw=0); a.fill_between(al[i&(al>=0)],e[i&(al>=0)],color='#b2182b',alpha=.75,lw=0); a.plot(al[i],e[i],'k-',lw=.8)
lead=(e[al<0].sum()+.5*e[al==0].sum())*h; a.axvline(0,color='k',lw=.6); a.set_xlabel(r'wave number $\alpha$ of the logarithmic spiral'); a.set_ylabel('energy density (total 1)'); a.set_title('(b) leading and trailing parts',fontsize=9); a.set_xlim(-8,16); a.set_ylim(0,None)
a.text(-7.6,.62*e.max(),'leading\n%.2f %%'%(100*lead),color='#2166ac',fontsize=8.5); a.text(8.6,.62*e.max(),'trailing\n%.2f %%'%(100-100*lead),color='#b2182b',fontsize=8.5)
fig.tight_layout(w_pad=1.2); fig.savefig(out); print('lead',lead,'omega',om)
P=np.exp(1j*np.outer(r,al))@b*h; pot=np.abs(P)*np.exp(-r/2); print('potential max at R',np.exp(r[pot.argmax()]),'density max',np.exp(r[np.abs(rel).argmax()]))
w=np.unwrap(np.angle(P)); wS=np.unwrap(np.angle(S))
for q in(1,2,3,4): i=np.argmin(abs(r-np.log(q))); print('R',q,'pitch potential %.1f density %.1f'%(np.degrees(np.arctan(2/np.gradient(w,r)[i])),np.degrees(np.arctan(2/np.gradient(wS,r)[i]))),'ampl pot %.2f dens %.2f'%(pot[i]/pot.max(),abs(rel[i])))
