# figure.py LOGFOLDER OUT.pdf: draws limit.pdf from logs/t2limit.log and logs/budget.log (matplotlib)
import re,sys
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
a=open(sys.argv[1]+'/t2limit.log').read();b=open(sys.argv[1]+'/budget.log').read();plt.rcParams.update({'font.size':8.5,'pdf.fonttype':42})
se=float(re.search(r'T2/T1 0\.0832 share ([\d.]+)',a)[1]);pl=[float(x) for x in re.findall(r'one flip angle, TR [\d.]+ ms: best ([\d.]+)',a)];g=float(re.search(r'flip 18 deg, TR 5 ms: ([\d.]+)',a)[1]);gb=float(re.search(r'best on a grid, T1 known: ([\d.]+)',a)[1])
sp=[(float(x),float(y)) for x,y in re.findall(r'spread ([\d.]+) Hz .*?share between ([\d.]+)',a)];pt=[(float(x),float(y)) for x,y in re.findall(r'POINT .*?share T2 (-?[\d.]+), share T1 (-?[\d.]+)',b)]
f,(x,y,z)=plt.subplots(1,3,figsize=(9.6,2.9),gridspec_kw=dict(width_ratios=[1.05,1,1]))
L=[('two weak constant drives',1.),('pulse train, optimized for $T_2$',max(p[0] for p in pt)),('repeated spin-echo train',se),('spoiled pair, best setting',gb),('8 phase increments, 10 ms',pl[1]),('8 phase increments, 4.5 ms',pl[0]),(r'spoiled pair, 18$^\circ$, $\pm2^\circ$',g)][::-1]
x.barh(range(len(L)),[v for _,v in L],color=['#7a9cc6']*(len(L)-1)+['#2c5f9e']);x.set_yticks(range(len(L)),[n for n,_ in L]);x.axvline(1,color='k',lw=1.2);x.set_xlim(0,1.18);x.set_xlabel('share of the $T_2$ limit')
for i,(_,v) in enumerate(L): x.text(v+.015,i,('1' if v==1 else '%.3f'%v),va='center',fontsize=7.5)
q=[s for s in sp if s[0]>0];y.semilogx([s[0] for s in q],[s[1] for s in q],'o-',color='#2c5f9e',ms=3.5,label='constant drives, best of all');y.axhline(se,color='#b5482a',ls='--',label='spin-echo train');y.axhline(1,color='k',lw=1.2);y.set_ylim(0,1.08);y.set_xlabel('field spread, standard deviation (Hz)');y.set_ylabel('share of the $T_2$ limit');y.legend(frameon=False,fontsize=7.5,loc='lower left')
z.plot([0,1],[1,0],'k-',lw=1.2);z.fill_between([0,1],[1,0],[1.08,1.08],color='#dddddd');z.fill_between([1,1.08],[0,0],[1.08,1.08],color='#dddddd');z.plot([p[0] for p in pt],[p[1] for p in pt],'o',color='#2c5f9e',ms=4);z.set_xlim(0,1.08);z.set_ylim(0,1.08);z.set_xlabel('share for $T_2$');z.set_ylabel('share for $T_1$ (same scale)');z.text(.6,.72,'excluded for\nevery sequence',fontsize=8);z.set_aspect('equal')
f.tight_layout();f.savefig(sys.argv[2],metadata={'CreationDate':None})
