"""Figure 1 (the lattices) and Figure 2 (D and the pair binding energy) of the paper; floating point.   usage: figure.py OUTFOLDER"""
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0] if '/' in __file__ else '.')
import numpy as np, matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
from links_scan import forms
plt.rcParams.update({'font.size':9,'font.family':'serif','mathtext.fontset':'cm','pdf.fonttype':42}); out=sys.argv[1]
fig,ax=plt.subplots(1,2,figsize=(6.6,2.5)); a,b=ax
def pr(x,y,z): return x+.42*y,.30*y+z
def line(ax,p,q,**k): u,v=pr(*p),pr(*q); ax.plot([u[0],v[0]],[u[1],v[1]],solid_capstyle='round',**k)
strong=dict(color='black',lw=2.4,zorder=3); weak=dict(color='#c0392b',lw=.9,zorder=2); vert=dict(color='#2c5aa0',lw=.9,ls=(0,(4,2)),zorder=1)
S=[(0,0),(1,0),(1,1),(0,1)]                                     # (A): squares at the points of Z^3, equal sites joined
for X in range(2):
    for Y in range(2):
        for Z in range(2):
            o=(2.6*X,3.2*Y,2.0*Z); c=[(o[0]+x,o[1]+y,o[2]) for x,y in S]
            for i in range(4):
                line(a,c[i],c[(i+1)%4],**strong)
                for k,d in ((0,(2.6,0,0)),(1,(0,3.2,0)),(2,(0,0,2.0))):
                    if (X,Y,Z)[k]==0: line(a,c[i],tuple(c[i][m]+d[m] for m in range(3)),**weak)
a.set_title(r'(A) equal sites joined by $t^\prime$',fontsize=9)
for Z in range(2):                                              # (B): stacked checkerboard planes
    for x in range(6):
        for y in range(4):
            p=(x,y,1.9*Z)
            if x<5: line(b,p,(x+1,y,p[2]),**(strong if x%2==0 else weak))
            if y<3: line(b,p,(x,y+1,p[2]),**(strong if y%2==0 else weak))
            if Z==0: line(b,p,(x,y,1.9),**vert)
b.set_title(r'(B) stacked planes: $t^\prime$ (red), $s\,t^\prime$ (dashed)',fontsize=9)
for q in ax: q.set_aspect('equal'); q.axis('off')
fig.tight_layout(pad=.4); fig.savefig(out+'/figure1.pdf',metadata={'CreationDate':None}); plt.close(fig)
u=np.concatenate([np.linspace(.04,.5,24),np.linspace(.5,4.5,81)[1:],np.linspace(4.5,4.58,9)[1:]]); t={'p':np.eye(4).ravel(),'e':np.zeros(16)}; t['e'][[4,11]]=1; D={'p':[],'e':[]}; g=[]
for U in u:
    f=forms(U); V=f['A44']+f['A22']-2*f['A24']; g.append(2*f['g'])
    for k in t: D[k].append((t[k]@V@t[k])/(2*abs(t[k]@f['AX']@t[k])))
fig,(a,b)=plt.subplots(1,2,figsize=(6.6,2.55)); a.axhline(1,color='gray',lw=.7); a.plot(u,D['p'],color='black',lw=1.5,label='four parallel bonds'); a.plot(u,D['e'],color='#c0392b',lw=1.5,ls='--',label='two bonds, in the plane')
a.set_xlabel(r'repulsion $U$'); a.set_ylabel(r'$D(U)$'); a.set_xlim(0,4.6); a.set_ylim(.98,1.0085); a.legend(fontsize=7.5,frameon=False,loc='upper left',bbox_to_anchor=(.0,1.02)); a.annotate('$D<1$: the pairs order',(1.75,.9812),fontsize=7.5,color='gray')
b.plot(u,g,color='black',lw=1.5); b.set_xlabel(r'repulsion $U$'); b.set_ylabel(r'pair binding energy $2g$'); b.set_xlim(0,4.6); b.set_ylim(0,.043)
fig.tight_layout(pad=.5); fig.savefig(out+'/figure2.pdf',metadata={'CreationDate':None}); print('RESULT FIGURES')
