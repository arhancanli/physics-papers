# Published numbers against the needed widths (certificates.json, Table 1 of the paper) and the line 13.593 k T_c of the infinitely wide band. Energies in meV. With the argument "figure" the plot rise.pdf is written (needs matplotlib).
import numpy as np, sys, os, json
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from constants import top
C=13.593188; kB=0.0861733326; T=np.tanh
def r(W,A,t,N=300): j=np.arange(2*N+1); return top((2*A*W/(W*W+(2*np.pi*t*j[:,None])**2)).sum(1))      # spectrum: weights A at energies W, temperature t
def ceil(spec,lo=.02,hi=60):                                                          # largest t with r >= 1 (r falls with t at fixed spectrum)
    for _ in range(40): m=(lo*hi)**.5; lo,hi=(m,hi) if r(*spec(m),m)>=1 else (lo,m)
    return lo/kB
need={(c['kappa'],c['E']):c['C'] for c in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates.json'))) if c['kind']=='kappa' and c['side']==1}; pts=[]; bad=0
print('1. elemental metals, arXiv cond-mat/9604124, Tables II and III: calculated lambda, omega_log (K), measured T_c (K). Lower bound of the rise (Jensen): pi/2 lambda omega_log tanh(omega_log/2T)')
for el,l,o,Tc in (('Al',.44,270,1.18),('Pb',1.68,65,7.19),('V',1.19,245,5.40),('Nb',1.26,185,9.25),('Ta',.86,160,4.47),('Mo',.42,280,.92)):
    R=np.pi/2*l*o*T(o/2/Tc); t=R/C
    for _ in range(60): t=(t+np.pi/2*l*o*T(o/2/t)/C)/2
    pts.append((el,kB*Tc,kB*R)); bad+=R<C*Tc; print('   %-2s T_c %5.2f K: rise >= %5.1f meV = %6.1f k T_c; ceiling by the rule at least %5.1f K'%(el,Tc,kB*R,R/Tc,t))
print('2. YBa2Cu3O7, phonons computed in the local density approximation, arXiv 0707.4429, antibonding band: -Im Sigma saturates at 10.1 (nodal), 13.0 meV (antinodal), read by eye from Fig. 3; lambda 0.18, 0.22 (text)')
print('   infinitely wide band: needed at 92 K: %.1f meV; 13.0 meV allow %.1f K; all of lambda = 0.22 put at 80 meV: one-band ceiling %.1f K; needed lambda at 92 K for bosons below 80 meV: %.3f'%(C*kB*92,13/C/kB,ceil(lambda t:(np.array([80.]),np.array([.22*40]))),2/80*1/r(np.array([80.]),np.array([1.]),92*kB)))
pts.append(('YBCO',kB*92,13.)); W=13+np.pi*.22*kB*92; y=[need[k,15.]*kB*92 for k in (1.,2.,3.,5.)]; print('   largest half width at 92 K at most 13.0 + pi lambda k T = %.1f meV; needed with E = 15 k T = %.0f meV: kappa 1, 2, 3, 5: %.1f %.1f %.1f %.1f meV'%(W,15*kB*92,*y)); bad+=W>=min(y)
ok=bad==0 and pts[6][2]<C*pts[6][1]; print('materials','OK: all metals lie above the line (positive control), computed phonons of YBa2Cu3O7 below' if ok else 'FAILED')
if 'figure' in sys.argv:
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size':9,'font.family':'serif','mathtext.fontset':'cm'}); fg,ax=plt.subplots(figsize=(6.3,3.35)); x=np.array([.05,20]); ax.fill_between(x,.3,need[2.,40.]*x,color='.9',lw=0); ax.plot(x,C*x,'k',lw=1.1,ls=':'); ax.plot(x,need[1.,40.]*x,'k',lw=1.2); ax.plot(x,need[2.,40.]*x,'k',lw=1.2,ls='--')
    for i,(nm,a,b) in enumerate(pts):
        if i<6: ax.plot(a,b,'o',color='tab:blue',ms=5); ax.annotate('',(a,b*1.45),(a,b),arrowprops=dict(arrowstyle='->',color='tab:blue',lw=.9)); ax.text(a*(.9 if nm=='Mo' else 1.09),b*(.96 if nm!='Ta' else .8),nm,color='tab:blue',va='center',ha='right' if nm=='Mo' else 'left')
    ax.plot(pts[6][1],pts[6][2],'s',color='tab:red',ms=6); ax.text(pts[6][1]*.9,pts[6][2],'YBa$_2$Cu$_3$O$_7$,\ncomputed phonons',color='tab:red',ha='right',va='center')
    ax.text(.056,230,'dotted: infinitely wide band, 13.59\nsolid: $\\kappa=1$, %.2f\ndashed: $\\kappa=2$, %.2f'%tuple(np.floor(100*need[k,40.])/100 for k in (1.,2.)),va='center',fontsize=8); ax.text(1.05,2.1,'no boson glue in Eliashberg theory\nif every point $k$ lies here ($\\kappa\\leq2$)',color='.35')
    ax.set(xscale='log',yscale='log',xlim=(.05,20),ylim=(.9,400),xlabel=r'$k_{\rm B}T_c$ (meV)',ylabel=r'rise of $-\mathrm{Im}\,\Sigma_k$ (meV, half width)'); fg.tight_layout(pad=.4); fg.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','rise.pdf'),metadata={'CreationDate':None}); fg.savefig(sys.argv[sys.argv.index('figure')+1],dpi=130)
sys.exit(0 if ok else 1)
