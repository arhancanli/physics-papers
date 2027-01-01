import sys,os,numpy as np,matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from window import *; from spinorbit import gap,Kso,c; from data import table,P
plt.rcParams.update({'font.size':8.5,'font.family':'serif','pdf.fonttype':42}); s=TAB[:,1]; fig,ax=plt.subplots(1,2,figsize=(6.9,3.5))
for a in ax: a.fill_between(s,Yinv(s),s,color='#cfe3f5',lw=0); a.plot(s,s,'k',lw=1); a.plot(s,Yinv(s),'k',lw=1); a.set_xlim(0,1); a.set_ylim(0,1.03); a.set_xlabel('entropy $S=S_s/S_n$'); a.set_aspect('equal')
a=ax[0]; a.set_ylabel('spin part of the Knight shift $K=K_s/K_n$'); q=[np.array([ys(gap(t,True)**2*b) for b in c]).mean(0) for t in np.linspace(.06,.99,20)]; q=np.array(q); a.plot(q[:,1],q[:,0],color='#1f5fa8',ls='--',lw=1,label='clean d wave'); a.plot(s,C0*s,color='.45',ls=':',lw=1.2,label='$1.187\\,S$ (dirt, vortices)')
for n,m,col,lab in (('Ba H||c','o','#b3261e','Ba122, $H\\parallel c$'),('Ba H||a','s','#d98a1f','Ba122, $H\\parallel a$'),('Na H||c','^','#2b7a3d','NaFe(Co)As')):
    r=np.array([t[1:] for t in table() if t[0]==n],float); a.errorbar(r[:,4],r[:,2],yerr=r[:,3],fmt=m,ms=3.5,color=col,lw=.7,label=lab)
k=np.array(P['sr_k']); h=np.array(P['sr_c']); a.errorbar(h[:,1],k[:,1],yerr=k[:,2],fmt='D',ms=3.5,mfc='w',color='.4',lw=.7,label='Sr$_2$RuO$_4$, NMR'); a.errorbar([.41],[.66],xerr=[.03],yerr=[.06],fmt='*',ms=7,mfc='w',color='.4',lw=.7,label='same, neutrons'); a.legend(frameon=False,fontsize=6.3,loc='upper left',handlelength=1.6,borderaxespad=.2); a.text(.63,.2,'below',fontsize=8)
a=ax[1]; T=np.linspace(.08,.995,30); v=[gap(t)**2 for t in T]; S=[ys(x)[1] for x in v]
for b,col in ((.3,'#e7b0aa'),(1,'#d0635a'),(3,'#8c1d18')): a.plot(S,[Kso(x,b/t) for x,t in zip(v,T)],color=col,lw=1.3,label='spin-orbit scattering, %g $T_c$'%b)
a.plot(s,W(s,.6),color='.35',ls='-.',lw=1,label='upper line for $R=0.6$')
E=[tuple(map(float,l.split()[1:])) for l in open(os.path.join(sys.argv[1],'eliashberg.log')) if l.startswith('E 20')]
for lam,mu,m in ((.5,0,'v'),(1,.1,'o'),(2,.2,'s')): r=np.array([e for e in E if e[1]==lam and e[2]==mu]); a.plot(r[:,6],r[:,5],m,ms=4,mfc='w',color='#1f5fa8',label='strong coupling, $\\lambda=%g$'%lam)
a.axhline(1,color='#6a3d9a',lw=1.2,label='triplet, $d\\perp$ field'); a.legend(frameon=False,fontsize=6.3,loc='lower right',borderaxespad=.2)
fig.tight_layout(); fig.savefig(os.path.join(sys.argv[1],'window.pdf')); print('figure written')
