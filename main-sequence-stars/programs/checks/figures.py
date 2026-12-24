#!/usr/bin/env python3
"""Figures and printed tables of the paper from the logs (no proof depends on this).  figures.py LOG-FOLDER FIGURE-FOLDER"""
import sys,glob,re,math
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
O,D=sys.argv[1:3]; plt.rcParams.update({'font.size':9,'font.family':'serif','mathtext.fontset':'cm','axes.linewidth':.7,'pdf.fonttype':42})
def cells(folder):
    C=[]
    for f in glob.glob(folder+'/seq_*.txt'):
        for l in open(f):
            w=l.split()
            if w[0]=='CELL': c={'M':float(w[1]),'t':float(w[2]),'cc':int(w[3]),'box':float(w[4])}; C.append(c)
            else: c[w[0]]=[float(x) for x in w[1:]]
    return sorted(C,key=lambda c:c['M'])
C=cells(O+'/A_box8'); B={(c['M'],c['t']):c for c in cells(O+'/A_box6')}; N=('lnPc','lnTc','lnR','lnL'); BIG=[c for c in C if c['t']>1e-6]
ev=lambda p,m:sum(a*m**j for j,a in enumerate(p[1:]))
def at(M,k):
    c=min((c for c in BIG if abs(M-c['M'])<=c['t']),key=lambda c:abs(M-c['M'])/c['t']); return ev(c[k],(M-c['M'])/c['t'])
# radius of uniqueness around the star itself: the larger box, minus the distance of the two polynomials, minus the error of the first
def rad(c):
    b=c['box']*.999; d=B.get((c['M'],c['t']))
    if d and 'lnL' in d: b=max(b,d['box']*.999-max(sum(abs(x-y) for x,y in zip(c[k][1:],d[k][1:])) for k in N))
    return b-1.001*max(c[k][0] for k in N)
r=[(c['M']-c['t'],c['M']+c['t'],rad(c)) for c in BIG]; print('radius of uniqueness: min %.3e'%min(x[2] for x in r))
for lim in (9.9e-7,1e-7,9e-9):
    seg=[]
    for x,y,z in r:
        if z>=lim:
            if seg and x<=seg[-1][1]: seg[-1][1]=y
            else: seg.append([x,y])
    print('  at least %.1e for M in'%lim,[(round(x,6),round(y,6)) for x,y in seg])
print('  radius/(M-M*) above the onset at least %.2e'%min(z/(y-1.31839636) for x,y,z in r if x>1.3184))
sig4pi=4*math.pi*(7.565733e-15*2.99792458e10/4)*(6.957e10)**2/3.828e33; Teff=lambda M:math.exp((at(M,'lnL')-2*at(M,'lnR')-math.log(sig4pi))/4)
a_=(0.39704170,8.52762600,0.00025546,5.43288900,5.56357900,0.78866060,0.00586685); b_=(1.71535900,6.59778800,10.08855000,1.01249500,0.07490166,0.01077422,3.08223400,17.84778000,0.00022582)
Lf=lambda M:(a_[0]*M**5.5+a_[1]*M**11)/(a_[2]+M**3+a_[3]*M**5+a_[4]*M**7+a_[5]*M**8+a_[6]*M**9.5)
Rf=lambda M:(b_[0]*M**2.5+b_[1]*M**6.5+b_[2]*M**11+b_[3]*M**19+b_[4]*M**19.5)/(b_[5]+b_[6]*M**2+b_[7]*M**8.5+M**18.5+b_[8]*M**19.5)
kf=lambda M:(math.log(Lf(M*1.0001))-math.log(Lf(M/1.0001)))/(2*math.log(1.0001))
Tf=lambda M:math.exp((math.log(Lf(M))-2*math.log(Rf(M))-math.log(sig4pi))/4)
print(' M  L R Tc Pc rho_c Teff k g0 | base r/R T_base m_env/M r_c')
Rg,mu,a=8.314462618e7,1/(1.4+.75*.28+.01),7.565733e-15
for M in (.7,.8,.9,1.,1.1,1.2,1.3,1.31839636,1.35,1.4):
    L,Rr,T,P=(math.exp(at(M,k)) for k in('lnL','lnR','lnTc','lnPc')); rho=mu*(P-a*T**4/3)/(Rg*T); cc=M>1.3184
    print('%.8g %.10f %.10f %.2f %.6e %.4f %.1f %.4f %.4f | %.4f %.4g %.2e %s'%(M,L,Rr,T,P,rho,Teff(M),M*at(M,'dlnL'),at(M,'g0'),math.exp(at(M,'base_lnr'))/Rr,math.exp(at(M,'tb2')),1-at(M,'base_m')/M,'%.5f'%math.exp(at(M,'lnxc')/2) if cc else '-'))
print(' M  L Lfit ratio R Rfit k kfit Teff Tfit')
for M in (.7,.8,.9,1.,1.1,1.2,1.3,1.35,1.4): print('%.2f %.3f %.3f %.2f %.3f %.3f %.2f %.2f %.0f %.0f'%(M,math.exp(at(M,'lnL')),Lf(M),Lf(M)/math.exp(at(M,'lnL')),math.exp(at(M,'lnR')),Rf(M),M*at(M,'dlnL'),kf(M),Teff(M),Tf(M)))
X=np.linspace(.7,1.4,281); MS=1.31839636
# 1: luminosity against effective temperature, with the certified band magnified
f,ax=plt.subplots(figsize=(4.9,4.1)); ax.plot([Teff(M) for M in X],[math.exp(at(M,'lnL')) for M in X],'k-',lw=1.5,label='model stars of this paper (certified)'); ax.plot([Tf(M) for M in X],[Lf(M) for M in X],'--',color='0.45',lw=1.1,label='fit to published models')
for M in (.7,.8,.9,1.,1.1,1.2,1.3,1.4):
    ax.plot(Teff(M),math.exp(at(M,'lnL')),'ko',ms=3.2); ax.annotate('%.1f'%M,(Teff(M),math.exp(at(M,'lnL'))),textcoords='offset points',xytext=((7,-8) if M<1.35 else (-15,-9)),fontsize=8); ax.plot(Tf(M),Lf(M),'o',color='0.45',ms=2.6)
for M in (.7,1.,1.4): ax.annotate('%.1f'%M,(Tf(M),Lf(M)),textcoords='offset points',xytext=(-17,2),fontsize=8,color='0.4')
ax.plot(Teff(MS),math.exp(at(MS,'lnL')),'r*',ms=9,label=r'$M_*=1.31839636$: a convective core appears'); ax.set_yscale('log'); ax.set_xscale('log'); ax.set_xlim(7600,2800); ax.set_ylim(.04,6); ax.set_xticks([7000,6000,5000,4000,3000]); ax.set_xticklabels(['7000','6000','5000','4000','3000']); ax.xaxis.set_minor_formatter(matplotlib.ticker.NullFormatter()); ax.set_xlabel(r'effective temperature $T_{\rm eff}$ (K)'); ax.set_ylabel(r'luminosity $L/L_\odot$'); ax.legend(loc='upper right',fontsize=7.4,frameon=False)
c=min(BIG,key=lambda c:abs(c['M']-1)); eL,eR=c['lnL'][0],c['lnR'][0]; eT=(eL+2*eR)/4; kL,kT=c['dlnL'][1],(c['dlnL'][1]-2*c['dlnR'][1])/4; ins=ax.inset_axes([.11,.105,.30,.26]); q=np.linspace(-1.2e-9,1.2e-9,121)
for d in q: ins.add_patch(plt.Rectangle(((kT*d-eT)*1e9,(kL*d-eL)*1e9),2e9*eT,2e9*eL,color='0.8',lw=0))
ins.plot(kT*q*1e9,kL*q*1e9,'k-',lw=1); ins.set_xlim(.6,-.6); ins.set_ylim(-3,3); ins.tick_params(labelsize=6.5,pad=1.5); ins.set_title(r'at $M=1$, both axes $\times10^{9}$',fontsize=7); ins.set_xlabel(r'$\Delta\ln T_{\rm eff}$',fontsize=7,labelpad=1); ins.set_ylabel(r'$\Delta\ln L$',fontsize=7,labelpad=-2); f.tight_layout(); f.savefig(D+'/fig-hr.pdf')
# 2: slope k and radius
f,(a1,a2)=plt.subplots(1,2,figsize=(6.2,2.7)); a1.plot(X,[M*at(M,'dlnL') for M in X],'k-',label='this model'); a1.plot(X,[kf(M) for M in X],'--',color='0.45',label='fit to published models'); a1.set_ylabel(r'$k={\rm d}\ln L/{\rm d}\ln M$'); a2.plot(X,[math.exp(at(M,'lnR')) for M in X],'k-'); a2.plot(X,[Rf(M) for M in X],'--',color='0.45'); a2.set_ylabel(r'$R/R_\odot$')
for q in (a1,a2): q.axvline(MS,color='r',lw=.6,ls=':'); q.set_xlabel(r'$M/M_\odot$'); q.set_xlim(.7,1.4)
a1.set_ylim(4.2,5.6); a1.legend(frameon=False,fontsize=8,loc='lower left'); f.tight_layout(); f.savefig(D+'/fig-laws.pdf')
# 3: layers; growth of the core
f,(a1,a2)=plt.subplots(1,2,figsize=(6.2,2.8)); base=[math.exp(at(M,'base_lnr')-at(M,'lnR')) for M in X]; XC=np.r_[MS+1e-5,np.linspace(MS+2e-4,1.4,150)]; core=[math.exp(at(M,'lnxc')/2-at(M,'lnR')) for M in XC]
a1.fill_between(X,base,1,color='0.75'); a1.fill_between(np.r_[MS,XC],0,np.r_[0,core],color='0.75'); a1.plot(X,base,'k-',lw=.9); a1.plot(np.r_[MS,XC],np.r_[0,core],'k-',lw=.9); a1.set_xlim(.7,1.4); a1.set_ylim(0,1); a1.set_xlabel(r'$M/M_\odot$'); a1.set_ylabel(r'$r/R$'); a1.text(1.0,.5,'radiative',ha='center',fontsize=8.5); a1.annotate('convective envelope',(.80,.945),(.80,.74),fontsize=7.5,arrowprops=dict(arrowstyle='-',lw=.5)); a1.annotate('convective core',(1.375,.035),(1.04,.12),fontsize=7.5,arrowprops=dict(arrowstyle='-',lw=.5))
dd=np.linspace(0,.02,81); a2.plot(1e3*dd[1:],[1e3*math.exp(at(MS+d,'lnxc')) for d in dd[1:]],'k-',label=r'$r_c^2$'); a2.plot(1e3*dd,1e3*.0640328*dd,'--',color='0.45',lw=.9,label=r'$0.06403\,(M-M_*)$'); a2.set_xlabel(r'$10^3(M-M_*)/M_\odot$'); a2.set_ylabel(r'$10^3\,r_c^2/R_\odot^2$'); a2.set_xlim(0,20); a2.set_ylim(0,None); a2.legend(frameon=False,fontsize=8,loc='upper left'); f.tight_layout(); f.savefig(D+'/fig-layers.pdf')
# 4: differences between the star and the star with a radiative centre
T=[]
for l in open(O+'/C_expansion.log'):
    m=re.match(r'd=(\S+) x_c/d (\S+) lnTc/d\^2 (\S+) lnPc/d\^3 (\S+) lnR/d\^3.5 (\S+) lnL/d\^3.5 (\S+)',l)
    if m: d=float(m[1]); T.append((d,abs(float(m[3]))*d**2,float(m[4])*d**3,abs(float(m[5]))*d**3.5,float(m[6])*d**3.5))
T=np.array(T); f,ax=plt.subplots(figsize=(4.7,3.3))
for j,(n,mk,s) in enumerate(((r'$|\Delta\ln T_c|$, slope 2','o',2),(r'$|\Delta\ln P_c|$, slope 3','s',3),(r'$|\Delta\ln L|$, slope 7/2','^',3.5),(r'$|\Delta\ln R|$, slope 7/2','v',3.5))):
    y=T[:,(1,2,4,3)[j]]; ax.loglog(T[:,0],y,mk,ms=3.5,color='k',mfc=('k','w','0.6','w')[j],label=n); ax.loglog(T[:,0],y[-1]*(T[:,0]/T[-1,0])**s,'-',lw=.6,color='0.5')
ax.set_xlabel(r'$(M-M_*)/M_\odot$'); ax.set_ylabel('difference'); ax.legend(frameon=False,fontsize=8); f.tight_layout(); f.savefig(D+'/fig-onset.pdf'); print('RESULT True figures')
