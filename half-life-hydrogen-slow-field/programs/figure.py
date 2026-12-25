# Figure 1: F times the logarithm of the decay rate, one-dimensional atoms, from logs/runs.log and logs/reference.json. Floating point.
import numpy as np, re, json, os, sys
import matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
here=os.path.dirname(os.path.abspath(__file__)); out=sys.argv[1] if len(sys.argv)>1 else here+'/../figure1.pdf'
plt.rcParams.update({'font.size':8.5,'font.family':'serif','mathtext.fontset':'cm','axes.linewidth':.6,'pdf.fonttype':42})
a=np.array([[float(q) for q in m.groups()] for m in (re.match(r'RESULT pot (\d) F (\S+) Z \S+ gamma (\S+) E0 \S+ lossHC (\S+)',l) for l in open(here+'/logs/runs.log')) if m]); ref=json.load(open(here+'/logs/reference.json'))
g=lambda y:1.5/y*((1+.5/y**2)*np.arcsinh(y)-np.sqrt(1+y*y)/2/y); col={.08:'#7a7a7a',.06:'#d95f02',.045:'#1b9e77',.035:'#3b4cc0',.04:'#d95f02',.03:'#1b9e77',.025:'#3b4cc0'}; mk={.08:'v',.06:'s',.045:'o',.035:'^',.04:'s',.03:'o',.025:'^'}
fig,ax=plt.subplots(1,3,figsize=(6.9,2.75),gridspec_kw={'width_ratios':[1,1,1],'wspace':.33})
for i,(pot,Fs,t) in enumerate(((1,(.08,.06,.045,.035),'(a) atom with one level'),(0,(.04,.03,.025),'(b) soft Coulomb atom'),(0,(.025,),'(c) part of (b), $F=0.025$'))):
    for F in Fs:
        s=a[(a[:,0]==pot)&(a[:,1]==F)&(a[:,3]>0)]; s=s[np.argsort(s[:,2])]; y=s[:,2]; v=F*np.log(s[:,3]*y*F/np.pi)
        if i==2: k=(y>.92995)&(y<.99005); ax[i].plot(y[k],v[k],'-',c=col[F],lw=.5,alpha=.6); y,v=y[k],v[k]
        ax[i].plot(y,v,mk[F],c=col[F],ms=2.1 if i<2 else 2.4,mew=0,label='$F=%g$'%F)
        r=np.linspace(.17 if i<2 else .93,1.01 if i<2 else .99,200); ax[i].plot(r,F*np.log(ref['%d %.3f'%(pot,F)])+2/3*(1-g(r)),'-',c=col[F],lw=.9)
    ax[i].set_title(t,fontsize=8.5); ax[i].set_xlabel(r'$\omega/F$'); ax[i].tick_params(width=.5,length=2.5)
    if i<2: ax[i].legend(fontsize=6.8,handletextpad=.1,frameon=False,ncol=2,loc='lower center',columnspacing=.8,borderpad=0); ax[i].set_xlim(.15,1.03)
ax[0].set_ylabel(r'$F\,\log\,(\mathrm{rate})$'); ax[0].set_ylim(-.9,-.6); ax[1].set_ylim(-.55,-.34); ax[2].set_ylim(-.505,-.395)
fig.savefig(out,bbox_inches='tight',metadata={'CreationDate':None,'Producer':None,'Creator':None}); print('RESULT figure DONE')
