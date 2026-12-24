# Draws figure.pdf: magnetic surfaces of the three equilibria in the (R,Z) plane, and their safety factors. Floating point, for illustration only.
import os, sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from equilibrium import Eq
from modes_test import theta_map
plt.rcParams.update({'font.size':9,'pdf.fonttype':42,'font.family':'serif'}); fig,ax=plt.subplots(1,4,figsize=(7.4,2.55),gridspec_kw=dict(width_ratios=[.86,.86,1.25,1.25]))
t=np.linspace(0,2*np.pi,721); st={'A':'-','B':'--','C':':'}
for a,n in zip(ax,'ABC'):
    e=Eq(n)
    for s in (.2,.4,.6,.8,1.0):
        R,Z,*_=e.surf(s,t); a.plot(R,Z,'-',color='k' if s==1 else '0.55',lw=2.0 if s==1 else .8)
    a.plot([1],[0],'k+',ms=6); a.set_aspect('equal'); a.set_title('%s: $F_0^2=%g$'%(n,e.F2min),fontsize=9); a.set_xlabel('$R$'); a.set_ylim(-.95,.95); a.set_xlim((.55,1.42) if n!='C' else (.27,1.57)); a.set_yticks([-.5,0,.5]); a.set_xticks([.7,1,1.3] if n!='C' else [.5,1,1.5])
    s=np.linspace(.02,1,40); q=[theta_map(e,x)[1] for x in s]; ax[3].plot(s**2,q,'k'+st[n],lw=1.2,label=n)
ax[0].set_ylabel('$Z$'); ax[3].set_xlabel(r'$\psi/\psi_b$'); ax[3].set_title('safety factor $q$',fontsize=9); ax[3].set_ylim(1,4); ax[3].set_xlim(0,1); ax[3].set_xticks([0,.5,1]); ax[3].legend(frameon=False,fontsize=8)
fig.tight_layout(pad=.4,w_pad=.7); out=sys.argv[1] if len(sys.argv)>1 else 'figure.pdf'; fig.savefig(out,metadata={'CreationDate':None,'Author':None}); print('RESULT figure written')
