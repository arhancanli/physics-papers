# Figures (illustrations only, plotted from floating-point approximations; the certified numbers are printed as marks). usage: figure.py FOLDER OUTFOLDER   (FOLDER = output folder of verify.sh)
import sys, os, json, numpy as np
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
F,O=sys.argv[1:3]; plt.rcParams.update({'font.size':9,'font.family':'serif','mathtext.fontset':'cm','axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
RED='#b5382a'; BLUE='#1f4e8c'; GREY='#777777'; GREEN='#2f7d4f'; FSR=35.2e9
T=[]
for s in 'CDEABF':
    q=np.load(F+'/data/sweep_%s.npz'%s); T+=[(float(a),float(h),U) for a,h,U in zip(q['z0'],q['h'],q['U'])]
A=np.load(F+'/data/arc_fold.npz')
def u_at(z): t=[t for t in T if abs(z-t[0])<=t[1]][0]; d=z-t[0]; return t[2][0]+d*t[2][1]+d*d*t[2][2]
def val(U,x): k=np.arange(len(U)); w=np.where(k==0,1.,2.); return (w*U)@np.cos(np.outer(k,x))
# 1: pulse
fig,ax=plt.subplots(1,2,figsize=(6.6,2.6)); x=np.linspace(-.6,.6,2001)
for z,c in ((5.,GREY),(7.,GREEN),(9.6,BLUE)): ax[0].plot(x,abs(val(u_at(z),x))**2,color=c,lw=1.2,label=r'$\zeta=%g$'%z)
ax[0].set_xlabel(r'angle $x$ (the whole ring is $2\pi$)'); ax[0].set_ylabel(r'$|u|^2$'); ax[0].legend(frameon=False,fontsize=8); ax[0].set_title(r'$f=2.8$ (5 mW)',fontsize=9)
B=np.load(F+'/data/point_f68.npz')['U'][0]; ps=1e12/(2*np.pi*FSR); x=np.linspace(-.35,.35,3001)
ax[1].plot(x*ps,abs(val(B,x))**2,color=RED,lw=1.2,label=r'$f=6.8,\ \zeta=56$'); ax[1].plot(x*ps,abs(val(u_at(9.6),x))**2,color=BLUE,lw=1.2,label=r'$f=2.8,\ \zeta=9.6$'); ax[1].set_xlabel('time at a fixed place (ps)'); ax[1].legend(frameon=False,fontsize=8); ax[1].set_title('the two powers on one scale',fontsize=9)
plt.tight_layout(); plt.savefig(O+'/pulse.pdf'); plt.close()
# 2: spectrum
fig,ax=plt.subplots(1,2,figsize=(6.6,2.5),sharey=True)
for a,U,c,t in ((ax[0],u_at(9.6),BLUE,r'$f=2.8,\ \zeta=9.6$'),(ax[1],B,RED,r'$f=6.8,\ \zeta=56$')):
    p=np.concatenate([abs(U[:0:-1]),abs(U)])**2; m=np.arange(-len(U)+1,len(U)); y=10*np.log10(p/abs(U[1])**2); s=abs(m)<=45; a.vlines(m[s],-32,y[s],color=c,lw=.8); a.axhline(-3.01,color='k',lw=.6,ls=':'); a.set_ylim(-32,11); a.set_xlabel(r'mode number $\mu$'); a.set_title(t,fontsize=9)
ax[0].set_ylabel('power relative to\nline 1 (dB)'); ax[0].text(45,-2,'half power',fontsize=7,ha='right'); plt.tight_layout(); plt.savefig(O+'/spectrum.pdf'); plt.close()
# 3: curve and eigenvalues; right column: close to the fold
C=[json.loads(l) for s in 'CDEABF' for l in open(F+'/logs/sweep_%s.jsonl'%s)]; fig,ax=plt.subplots(2,2,figsize=(6.6,4.2),gridspec_kw={'height_ratios':[1.25,1],'width_ratios':[1.9,1]})
zz=np.array([t[0] for t in T]); pk=np.array([abs(val(t[2][0],np.array([0.])))[0]**2 for t in T]); zh=4.7855; az=A['Z'][:,0]; ap=np.array([abs(val(U[0],np.array([0.])))[0]**2 for U in A['U']]); i0=int(np.argmax(az)); o=np.argsort(zz); zz,pk=zz[o],pk[o]; s=zz>=zh
for a in ax[0]: a.plot(zz[~s],pk[~s],color=RED,ls='--',lw=1.4); a.plot(np.r_[zz[s],az[:i0+1]],np.r_[pk[s],ap[:i0+1]],color=BLUE,lw=1.8); a.plot(az[i0:],ap[i0:],color=RED,ls='--',lw=1.4); a.plot([9.6716433],[ap[i0]],'s',color='k',ms=4)
ph=np.interp(zh,zz,pk); a=ax[0,0]; a.plot([zh],[ph],'o',color='k',ms=4); a.annotate('Hopf point\n$[4.7854652,\\,4.7856257]$',(zh,ph),(4.3,16.2),fontsize=8,arrowprops=dict(arrowstyle='-',lw=.5)); a.set_ylim(10,20.5); a.set_ylabel(r'$|u_\zeta(0)|^2$'); a.text(7.2,13.7,'stable',color=BLUE,fontsize=9); a.text(4.95,10.6,'unstable',color=RED,fontsize=8); a.set_xlim(4.1,9.95)
a=ax[0,1]; a.set_xlim(9.48,9.69); a.set_ylim(18.3,19.6); a.text(9.50,19.45,'fold  $9.6716433(8)$',fontsize=8); a.text(9.54,19.08,'stable',color=BLUE,fontsize=8,ha='right'); a.text(9.60,18.42,'unstable',color=RED,fontsize=8); a.set_title('close to the fold',fontsize=9)
xs=[];ys=[]
for r in sorted(C,key=lambda r:r['z0']):
    if r['even']['crit']: xs.append(r['z0']); ys.append(r['even']['crit'][0][0])
xs=np.array(xs);ys=np.array(ys); k=xs<7.; a=ax[1,0]; a.plot(xs[k],ys[k],color=BLUE,lw=1.4); a.text(5.75,-.2,'pair of complex eigenvalues',fontsize=8,color=BLUE); a.plot([zh],[0],'o',color='k',ms=4); a.axhline(0,color='k',lw=.6); a.set_ylim(-.62,.25); a.set_xlim(4.1,9.95); a.set_xlabel(r'detuning $\zeta$'); a.set_ylabel(r'$\mathrm{Re}\,\lambda$')
q=[(r['z0'],r['even']['ev'][0]) for r in [json.loads(l) for l in open(F+'/logs/arc_fold.jsonl')] if r['even']['ev']]; q=np.array(q); j=int(np.argmax(q[:,0])); a=ax[1,1]; a.plot(q[:j+1,0],q[:j+1,1],color=BLUE,lw=1.4); a.plot(q[j:,0],q[j:,1],color=RED,ls='--',lw=1.4); a.plot([9.6716433],[0],'s',color='k',ms=4); a.axhline(0,color='k',lw=.6); a.set_xlim(9.48,9.69); a.set_ylim(-.62,1.6); a.text(9.50,.35,'real eigenvalue',fontsize=8); a.set_xlabel(r'detuning $\zeta$')
plt.tight_layout(); plt.savefig(O+'/curve.pdf'); plt.close()
print('RESULT figure done')
