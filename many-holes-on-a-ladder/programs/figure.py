"""Figure 1 of the paper. usage: figure.py OUT.pdf"""
import sys, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Rectangle
plt.rcParams.update({'font.size':8,'font.family':'serif','mathtext.fontset':'cm'})
f,ax=plt.subplots(figsize=(6.9,3.0)); ax.set_xlim(-.9,20.9); ax.set_ylim(-4.15,3.0); ax.axis('off')
H={3:(1,),4:(0,),11:(0,),13:(1,)}; n=21
def ladder(x0,m,y,hol,s=1.,ms=4.6):
    for i in range(m):
        ax.plot([x0+i*s]*2,[y,y+.9],color='.55',lw=1,zorder=1)
        if i<m-1:
            for a in (0,.9): ax.plot([x0+i*s,x0+(i+1)*s],[y+a]*2,color='.55',lw=1,zorder=1)
        for a in (0,1):
            h=a in hol.get(i,()); ax.plot(x0+i*s,y+.9*a,'o',ms=ms,mfc='white' if h else 'k',mec='C3' if h else 'k',mew=1.3 if h else .5,zorder=3)
ladder(0,n,0,H)
for i in H: ax.add_patch(Rectangle((i-.33,-.3),.66,1.5,fc='C3',alpha=.13,lw=0))
def brace(a,b,t,c): ax.annotate('',(a-.35,1.42),(b+.35,1.42),arrowprops=dict(arrowstyle='<->',color=c,lw=.9)); ax.text((a+b)/2,1.56,t,ha='center',va='bottom',color=c,fontsize=7.5)
brace(5,10,'long gap: 6 rungs, at least\n'+r"$Y+Y'+\kappa+6\,E_L(0)/L$",'C0'); brace(12,12,'short gap:\nkept','C2'); brace(14,20,'long gap (goes on round the ring)','C0'); brace(0,2,'(ring)','C0')
for a,c in ((5,'C0'),(9,'C0'),(14,'C0'),(1,'C0')): ax.add_patch(Rectangle((a-.3,-.22),1.6,1.34,fc=c,alpha=.18,lw=0))
for a,t in ((5.5,'$Y$'),(9.5,"$Y'$"),(14.5,'$Y$'),(1.5,"$Y'$")): ax.text(a,.45,t,ha='center',va='center',color='C0',fontsize=8)
for j,(a,c) in enumerate(((4,'C0'),(8,'C0'),(10,'C2'),(11,'C2'))): ax.plot([a-.4,a-.4,a+3.4,a+3.4],[-.45-.24*j,-.6-.24*j,-.6-.24*j,-.45-.24*j],color=c,lw=1)
ax.text(-.5,-.95,'some windows\nof 4 rungs',fontsize=7.5,va='center')
for x,h,t in ((0,{0:(0,)},"one hole rung, first:\n$Y+\\kappa/2$, once"),(5.6,{0:(0,),2:(1,)},'gap of 1 rung:\n2 windows, each 1/2'),(11.2,{1:(0,),2:(1,)},"a close pair:\nno charge"),(16.8,{1:(0,),2:(1,),3:(0,)},'crowded: $f_3=3/4$,\n$f_2=1$')):
    ladder(x,4,-2.9,h); ax.add_patch(FancyBboxPatch((x-.3,-3.1),3.6,1.3,boxstyle='round,pad=.08',fc='none',ec='.6',lw=.7)); ax.text(x+1.5,-3.35,t,ha='center',va='top',fontsize=7.5)
f.savefig(sys.argv[1],bbox_inches='tight',pad_inches=.02)
