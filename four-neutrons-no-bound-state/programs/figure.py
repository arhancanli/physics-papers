# figure.pdf of the paper from the stored logs: certified bounds of both programs over q, plain values of program 3 (logs/ratio3.txt)
# usage: figure.py OUT.pdf
import glob,os,re,sys
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
H=os.path.dirname(os.path.abspath(__file__)); num=r'([-+0-9.e]+)'
txt=lambda p:''.join(open(f).read() for f in sorted(glob.glob(H+'/logs/'+p)))
iv=sorted((float(a),float(b),float(v)) for a,b,v in re.findall(r'^RESULT %s %s %s OK'%(num,num,num),txt('p1/*.txt'),re.M)); t=txt('p2/*.txt')
r={float(a):float(v) for a,v in re.findall(r'^RESULT q (\S+) bound (\S+)',t,re.M)}; S=sorted({(float(a),float(b),max(r[float(a)],r[float(b)])*(1+float(y)+5e-5)+float(x)+5e-5) for a,b,x,y in re.findall(r'^EPS \d+ (\S+) (\S+) (\S+) (\S+)',t,re.M)})
p3=sorted((float(q),float(v)) for q,v in re.findall(r'^RESULT ratio q (\S+) m 0.5 grid \S+ sgn 1 pw 1 top (\S+)',txt('ratio3.txt'),re.M))
plt.rcParams.update({'font.size':9,'font.family':'serif','mathtext.fontset':'cm','pdf.fonttype':42}); f,ax=plt.subplots(figsize=(6.3,3.3)); lo=1e-3
def steps(I,**k):
    X=[];Y=[]
    for a,b,v in I:
        if b<=lo: continue
        X+=[max(a,lo),b]; Y+=[v,v]
    ax.plot(X,Y,**k)
ax.axhline(1,color='k',lw=.9); steps(iv,color='#b2182b',lw=1.3,label='program 1, certified bound'); steps(S,color='#2166ac',lw=1.3,label='program 2, certified bound'); ax.plot([q for q,_ in p3],[v for _,v in p3],'o',ms=3.6,mfc='w',mec='#333333',label='program 3, plain value')
ax.set_xscale('log'); ax.set_xlim(lo,32); ax.set_ylim(0,1.08); ax.set_xlabel(r'momentum $q$ of the fourth neutron (fm$^{-1}$)'); ax.set_ylabel(r'largest ratio $-X_q/M_q$'); ax.text(1.2e-3,1.015,'needed: below 1',fontsize=8); ax.legend(loc='lower left',frameon=False,fontsize=8); ax.set_xticks([1e-3,1e-2,1e-1,1,10]); ax.set_xticklabels(['0.001','0.01','0.1','1','10'])
f.tight_layout(pad=.4); f.savefig(sys.argv[1],metadata={'CreationDate':None}); print('RESULT figure',len(iv),len(S),len(p3))
