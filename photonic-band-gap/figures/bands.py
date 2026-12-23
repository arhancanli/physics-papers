# floating-point band structure (direct rule, i.e. upper bounds) of the crystals along the usual path; not part of the proof
import sys,os,numpy as np
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,sys.argv[1] if len(sys.argv)>1 else os.path.join(H,'..','programs','program1'))
from pwlib import stars,frame,amat,gset,tmat,table; from structs import S,CL
from scipy.linalg import eigh
import matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.family':'serif','mathtext.fontset':'cm','font.serif':['cmr10'],'axes.formatter.use_mathtext':True,'font.size':9,'axes.linewidth':.6})
P=[('$\\Gamma$',(0,0,0)),('$X$',(1,0,0)),('$W$',(1,.5,0)),('$L$',(.5,.5,.5)),('$\\Gamma$',(0,0,0)),('$K$',(.75,.75,0))]
fig,ax=plt.subplots(1,3,figsize=(6.3,2.75),sharey=True)
for a,nm in zip(ax,'ABC'):
    st=[t for t in stars(27) if ''.join(map(str,t[0])) in S[nm]]; T,m=table(st,[S[nm][''.join(map(str,t[0]))]/1e4 for t in st])
    xs=[];Y=[];x0=0;tk=[0]
    for (_,p),(_,q) in zip(P,P[1:]):
        p,q=np.array(p,float),np.array(q,float); l=np.linalg.norm(q-p); n=max(8,int(round(24*l)))
        for t in np.linspace(0,1,n+1):
            k=p+t*(q-p)
            if not k.any(): k=k+1e-6*(q-p+p)/l if t==0 else p*1e-6
            g=gset(6.,k); b=frame(g,k)[1]; Y.append(np.sqrt(abs(eigh(amat(tmat(T,m,g,g),b,b),eigvals_only=True,subset_by_index=[0,7])))); xs.append(x0+t*l)
        x0+=l; tk.append(x0)
    Y=np.array(Y); w1,w2=CL[nm]['w1'],CL[nm]['w2']; print(nm,'max band 2 on path %.4f min band 3 %.4f'%(Y[:,1].max(),Y[:,2].min()))
    a.axhspan(w1,w2,color='0.82',lw=0); [a.plot(xs,Y[:,j],color='#1f4e79' if j<2 else '#a03c28',lw=.9) for j in range(8)]; [a.axvline(t,color='0.6',lw=.4) for t in tk]
    a.set_xticks(tk,[p[0] for p in P]); a.set_xlim(0,x0); a.set_ylim(0,.95); a.set_title('Crystal '+nm,fontsize=9); a.tick_params(length=2)
ax[0].set_ylabel('$\\omega a/(2\\pi c)$'); fig.tight_layout(pad=.4,w_pad=.8); fig.savefig(os.path.join(H,'bands.pdf'),metadata={'CreationDate':None,'Producer':None,'Creator':None})
