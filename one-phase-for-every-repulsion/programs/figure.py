# figure.py OUT.pdf : the figure of the paper. Steps: bound G of cells.txt at r = .25 (strip .235 to .25) and of Section 8; dots: gap of rings of 3 cells (floating point)
import sys,os,importlib.util,numpy as np
D=os.path.dirname(os.path.abspath(__file__)); s=importlib.util.spec_from_file_location('ed',os.path.join(D,'ed.py')); sys.argv=[sys.argv[0],*sys.argv[1:]]; E=importlib.util.module_from_spec(s); s.loader.exec_module(E)
import matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
r=.25; c=sorted((v[2],v[3],max(w[21] for w in E.F if w[2]<=v[2] and v[3]<=w[3] and w[4]<=r<=w[5])) for v in E.F if v[4]<r<=v[5]); x=[z for q in c for z in q[:2]]; y=[q[2] for q in c for _ in (0,1)]; uu=np.geomspace(320,1000,20)
U=[.03,.1,.25,.5,1,2,3,4,6,8,12,20,35,60,100,200,400,900]; g=[]
for u in U:
    z=[]
    for sg in (1,-1):
        L=[]
        for a in range(7):
            for b in range(7): L+=list(E.low(6,a,b,u,r,sg*(1 if a%2 else -1),sg*(1 if b%2 else -1),2 if a==b==3 else 1))
        L.sort(); z.append(L[1]-L[0])
    g.append(min(z))
f,ax=plt.subplots(figsize=(5.6,3.3)); ax.loglog(np.maximum(x,.02),y,color='#1f4e8c',lw=1.6,label='proved lower bound, every ring with 12 or more sites'); ax.loglog(uu,.725/uu,color='#1f4e8c',lw=1.6); ax.loglog(U,g,'o',ms=4.5,color='#c0561b',label='computed gap, ring with 6 sites (no proof)')
ax.fill_between(np.concatenate([np.maximum(x,.02),uu]),1e-4,np.concatenate([y,.725/uu]),color='#1f4e8c',alpha=.10,lw=0)
ax.set_xlim(.02,1000); ax.set_ylim(4e-4,2); ax.set_xlabel('repulsion U/t'); ax.set_ylabel('gap / t'); ax.text(.03,1.25,'band insulator',fontsize=9); ax.text(110,1.25,'Mott insulator',fontsize=9); ax.legend(frameon=False,fontsize=8,loc='lower left'); ax.spines[['top','right']].set_visible(False); f.tight_layout(); f.savefig(sys.argv[1],metadata={'CreationDate':None})
print('RESULT figure',' '.join('%g:%.4f'%z for z in zip(U,g)))
