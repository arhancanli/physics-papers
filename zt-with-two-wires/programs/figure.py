"""Figure 1 from seam.log (run seam.py before)."""
import re, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle as Q
d={}
for l in open('seam.log'):
    m=re.match(r'seam width ([\d.]+)  kappa share ([\d.]+)  c (\S+)\s+usual (\S+) (\S+)   two-wire (\S+) (\S+)',l)
    if m: w,k,c,_,u,_,t=map(float,m.groups()); d.setdefault((w,k),[]).append((c,u,t))
plt.rcParams.update({'font.size':8.5,'font.family':'serif','mathtext.fontset':'cm'})
f,(a,b)=plt.subplots(1,2,figsize=(6.9,2.5),gridspec_kw=dict(width_ratios=(1.25,1)))
a.add_patch(Q((0,0),10,5,fc='#dbe6f1',ec='k',lw=.8)); a.add_patch(Q((1.5,3),7,2,fc='#8c3b2a',ec='none')); a.add_patch(Q((2,3.5),6,1.5,fc='#dbe6f1',ec='none')); a.plot([0,10],[5,5],'k',lw=.8)
for x in (-.5,10): a.add_patch(Q((x,0),.5,5,fc='#777777',ec='k',lw=.8))
for x in (3.5,6.5): a.plot([x,x],[5,5.9],'k',lw=1.2); a.plot([x],[5],'ko',ms=3)
a.text(5,6.05,'probes: usual reading',ha='center'); a.text(5,4.1,'edge piece',ha='center'); a.annotate('seam',(5,3.2),(5,1.95),ha='center',arrowprops=dict(arrowstyle='-',lw=.6)); a.text(5,.75,'good material, local $zT=1$',ha='center')
a.text(-.75,2.5,'heater, current in',rotation=90,ha='right',va='center'); a.text(10.75,2.5,'sink, current out',rotation=270,ha='left',va='center'); a.set_xlim(-1.8,11.8); a.set_ylim(-.3,6.9); a.set_aspect('equal'); a.axis('off')
for (w,ls) in ((.5,'-'),(1.,'--')):
    q=sorted(d[(w,.3)]); x=[p[0] for p in q]; n='seam %.1f wide'%w
    b.loglog(x,[p[1] for p in q],ls,color='#8c3b2a',marker='o',ms=3,lw=1.2,label='usual, '+n); b.loglog(x,[p[2] for p in q],ls,color='#1f4e79',marker='s',ms=3,lw=1.2,label='two terminals, '+n)
b.axhline(1,color='k',lw=.7); b.text(.0011,1.1,'best local $zT$',fontsize=7.5); b.set_xlabel('conductivity of the seam / good material'); b.set_ylabel('$zT$ read'); b.set_ylim(.35,130); b.legend(fontsize=6.6,frameon=False,loc='upper right'); b.spines[['top','right']].set_visible(False)
f.tight_layout(pad=.4); f.savefig('../figure1.pdf',metadata={'CreationDate':None}); print('figure written',len(d),'curves')
