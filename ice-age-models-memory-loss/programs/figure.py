# Figure 1 from the numbers of float_check.py. usage: figure.py IN.npz OUT.pdf
import sys, numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
Z=np.load(sys.argv[1]); plt.rcParams.update({'font.size':8.5,'font.family':'serif','mathtext.fontset':'cm','axes.spines.top':False,'axes.spines.right':False})
f,ax=plt.subplots(4,1,figsize=(6.6,7.6),gridspec_kw=dict(hspace=.62,height_ratios=[1,1,1,1])); n1=Z['V1'].shape[0]; t=2140-np.arange(n1)/4; LR=[959,866,790,712,621,533,424,337,243,130,14]; RO=['XI','X','IX','VIII','VII','VI','V','IV','III','II','I']
for a,V,ti in ((ax[0],Z['V1'],'(a) oscillator model, 40 random starts at 2140 ka, computed insolation'),(ax[1],Z['V2'],'(b) the same model without orbital forcing (control)')):
    k=t>=1440; a.plot(t[k],V[k],lw=.45,color='#1f4e79',alpha=.55); a.set_xlim(2140,1440); a.set_title(ti,loc='left',fontsize=8.5); a.set_ylabel('ice volume $V$')
k=t<=1000
for a,x,y,on,ti in ((ax[2],t[k],Z['V1'][k][:,0],Z['on1'],'(c) oscillator model, last 1000 kyr: the one remaining orbit'),(ax[3],2000-np.arange(len(Z['P']))/4,Z['P'],Z['onP'],'(d) paced model, last 1000 kyr: the one remaining orbit')):
    q=x<=1000; a.plot(x[q],y[q],color='#1f4e79',lw=1); a.set_xlim(1000,0); a.set_title(ti,loc='left',fontsize=8.5,pad=13); a.set_ylabel('ice volume'); lo,hi=a.get_ylim(); a.set_ylim(lo,hi)
    for L,r in zip(LR,RO): a.axvline(L,color='#b5541c',lw=.9,ls=(0,(4,2)),zorder=0); a.text(L,hi+(hi-lo)*.02,r,color='#b5541c',ha='center',va='bottom',fontsize=7)
    a.plot(on,np.interp(on,x[q][::-1],y[q][::-1]),'v',color='k',ms=4)
ax[3].set_xlabel('age (thousand years before present)'); f.savefig(sys.argv[2],bbox_inches='tight',metadata={'CreationDate':None,'Creator':None,'Producer':None})
