"""Draws figure.pdf: numerical illustration of the limit formulas. usage: figure.py LOGDIR [OUTFILE]"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import tempfile; os.environ.setdefault('MPLCONFIGDIR',tempfile.mkdtemp())
import numpy as np, matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
D = sys.argv[1]; out = sys.argv[2] if len(sys.argv)>2 else os.path.join(D,'figure.pdf')
plt.rcParams.update({'font.size':9,'font.family':'serif','axes.linewidth':.6})
f,(a,b) = plt.subplots(1,2,figsize=(6.4,2.6)); t = np.linspace(0,8,1601)
for Om,st in ((.3,'-'),(1,'--'),(5,'-.')):
    O = np.sqrt(complex(Om**2-1/16)); a.plot(t,(1-np.exp(-.75*t)*(np.cos(O*t)+.75/O*np.sin(O*t))).real,st,lw=1,color='k',label=r'$\Omega=%g\,\Gamma$'%Om)
v = {l.split()[1]:float(l.split()[2]) for l in open(os.path.join(D,'formulas.log')) if l.startswith('VALUE')}
T = [.02,.2,1.,3.]; a.axhline(1,color='.6',lw=.6); a.plot(T,[v['g2_oscillator_%.2f'%x] for x in T],'s',ms=4,mfc='w',mec='k',mew=.8,label='oscillator')
a.set_xlabel(r'delay $\times\,\Gamma$'); a.set_ylabel(r'$g_2$'); a.set_xlim(0,8); a.set_ylim(0,1.75); a.legend(frameon=False,fontsize=7.5,ncol=2,loc='upper right',columnspacing=1)
C = np.array([[float(x) for x in l.split()[1:]] for l in open(os.path.join(D,'spectrum_second.log')) if l.startswith('CURVE 6')]); x = np.linspace(-12,12,2001); Om,Q = 6.,73.
S = Om**4/(2*np.pi*Q)*(x*x+1+Om**2/2)/((x*x+.25)*((Om**2+.5-x*x)**2+2.25*x*x))
m = abs(C[:,1])<12; b.plot(x,1.5*S,':',lw=1,color='.35',label=r"Mollow $\times\,T$"); b.plot(C[m,1],C[m,3],'-',lw=1,color='k',label=r'$\Gamma S_T$, $T=1.5$'); b.plot(C[m,1],C[m,2],'o',ms=2.6,mfc='w',mec='k',mew=.6,label='field modes')
b.set_xlabel(r'$x/\Gamma$ (frequency minus laser frequency)'); b.set_ylabel('photons per unit of $x$'); b.set_xlim(-12,12); b.set_ylim(0,None); b.legend(frameon=False,fontsize=7,loc='upper right')
f.tight_layout(); f.savefig(out,metadata={'CreationDate':None}); print('memory %.0f MB'%rss(200)); print('RESULT done')
