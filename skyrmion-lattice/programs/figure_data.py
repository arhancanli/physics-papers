"""Figures of the paper (floating point, matplotlib).  usage: python3 figure_data.py RESULTDIR OUTDIR"""
import json,os,sys,numpy as np
from scipy.optimize import brentq
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.family':'STIXGeneral','mathtext.fontset':'stix','font.size':9,'axes.linewidth':.6,'pdf.fonttype':42})
HERE=os.path.dirname(os.path.abspath(__file__)); D,O=sys.argv[1:3]; J=json.load(open(D+'/tables.json')); src=json.load(open(HERE+'/trials.json'))
HC=np.pi**2/16; x,w=np.polynomial.legendre.leggauss(200); x=.5*np.pi*(x+1); w=w*.5*np.pi
esp=lambda h:0. if h>=HC else -brentq(lambda e:w@np.sqrt(2*h*(1-np.cos(x))+2*e)-np.pi,1e-300,.6,xtol=1e-15)
E=[(lambda h,A=A,B=B,C=C,k=(12**.5 if ' ' in j else 1.):(h*C-B*B/(4*A))/k) for j,(A,B,C,_) in J['trials'].items()]; U=lambda h:min(f(h) for f in E)
Lh=[0.]+[r[0] for r in J['small']]+[r[0] for r in J['table']]+[.802]; Lv=[-.5]+[r[1] for r in J['small']]+[r[1] for r in J['table']]+[0.]; L=lambda h:np.interp(h,Lh,Lv)
h=np.linspace(0,.86,431); S=np.array([esp(t) for t in h]); u=np.array([U(t) for t in h]); l=L(h); cone=-(1-h)**2/2; I=(h>=.2)&(h<=.801)
f,(a,b)=plt.subplots(1,2,figsize=(6.5,2.75))
a.plot(h,S,color='#1f4e9c',lw=1.3,ls='--',label='best one-dimensional state'); a.plot(h[I],u[I],color='#b3261e',lw=1.6,label='explicit skyrmion lattice'); a.plot(h,l,color='k',lw=.9,label='lower bound, all states'); a.plot(h,cone,color='.55',lw=.9,ls=':',label='conical state (bulk only)')
a.set(xlabel='field $h$',ylabel='energy per area',xlim=(0,.86),ylim=(-.51,.02)); a.legend(frameon=False,fontsize=7,loc='lower right')
b.axhline(0,color='#1f4e9c',lw=1.3,ls='--'); b.plot(h[I],(u-S)[I],color='#b3261e',lw=1.6); b.plot(h,l-S,color='k',lw=.9); b.fill_between(h[I],(l-S)[I],(u-S)[I],color='#b3261e',alpha=.15,lw=0); b.axvline(HC,color='.7',lw=.6); b.text(HC+.008,-.0745,r'$\pi^2/16$',fontsize=7.5,color='.35')
b.set(xlabel='field $h$',ylabel='energy minus best 1D energy',xlim=(0,.86),ylim=(-.078,.012))
for q in (a,b): q.spines[['top','right']].set_visible(False); q.tick_params(width=.6,length=3)
f.tight_layout(w_pad=1.6); f.savefig(O+'/figure-energies.pdf'); plt.close(f)
def field(o,X):                                                       # X in units of the period
    d={}
    for i in range(-9,10):
        for j in range(-9,10):
            if i or j: d.setdefault(i*i+j*j-i*j,[]).append((i,j))
    N=np.zeros((3,)+X[0].shape)+0.; N[2]+=o['c'][0]
    for q,c,e in zip(sorted(d)[:o['shells']],o['c'][1:],o['d']):
        for i,j in d[q]:
            k=(i,(2*j-i)/3**.5); p=2*np.pi*(k[0]*X[0]+k[1]*X[1]); N[0]-=k[1]*e*np.sin(p); N[1]+=k[0]*e*np.sin(p); N[2]+=c*np.cos(p)
    return N/np.sqrt((N**2).sum(0))
f,ax=plt.subplots(1,3,figsize=(6.5,2.5)); W=9.
for q,k in zip(ax,('0.24','0.6','0.77')):
    o=next(o for o in src['lattice'] if o['h']==k); per=J['trials'][k][3]; g=np.linspace(-W,W,361); X=np.stack(np.meshgrid(g,g)); m=field(o,X/per)
    im=q.imshow(m[2],extent=(-W,W,-W,W),origin='lower',cmap='RdBu_r',vmin=-1,vmax=1,interpolation='bicubic'); g=np.linspace(-W+.6,W-.6,19); X=np.stack(np.meshgrid(g,g)); m=field(o,X/per); s=np.hypot(m[0],m[1])>.25
    q.quiver(X[0][s],X[1][s],m[0][s],m[1][s],pivot='mid',scale=21,width=.006,headwidth=4,headlength=4,headaxislength=3.5,color='k'); q.set_title('$h=%s$, period $%.2f$'%(k,per),fontsize=8.5); q.set_xticks([-8,0,8]); q.set_yticks([-8,0,8]); q.tick_params(width=.6,length=2.5,labelsize=7.5)
f.tight_layout(w_pad=.6,rect=(0,0,.93,1)); c=f.add_axes((.935,.2,.014,.6)); f.colorbar(im,cax=c,ticks=[-1,0,1]); c.tick_params(labelsize=7.5,length=2); c.set_title('$m_3$',fontsize=8.5); f.savefig(O+'/figure-lattices.pdf',dpi=250); print('RESULT figure_data OK')
