"""Figure of the paper (floating point)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flash_fv import *
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
plt.rcParams.update({"font.size":9,"axes.spines.top":False,"axes.spines.right":False,"font.family":"DejaVu Sans"})
fig,(a,b)=plt.subplots(1,2,figsize=(7.1,3.0)); ps=np.arange(0,31,2)/40; H=[];A=[]
for p in ps: B=delam(p); q=B.plates(B.top,B.bot); H.append(khalf(B)*q); A.append(karea(B)*q)
a.semilogy(ps,H,"o-",color="#1f4e9c",ms=3.5,lw=1.4); a.semilogy(ps,A,"s-",color="#c05a10",ms=3.5,lw=1.4)
a.axhline(C1,color="k",lw=.9,ls="--"); a.text(.0,1.9,"dashed: no layered disc falls below",fontsize=7.5,va="center")
a.text(.55,.36,"half time",color="#1f4e9c"); a.text(.16,.05,"area method",color="#c05a10",ha="center",va="top"); a.set_ylim(.012,2.6)
a.set_xlabel("share of the face above the delamination"); a.set_ylabel("flash value / value between plates"); a.set_title("(a) delaminated disc",fontsize=9,loc="left")
S=[(.05,.01,1,0),(.9,1,1,0),(.05,.01,1,0)]
for B,c,l,ls in ((slab([(1,1,1,0)],100),"k","uniform","-"),(slab(S,100),"#2a8a4a","two skins","--"),(slab([(.5,1,1,1000),(.5,1,1,0)],100),"#1f4e9c","glue line","-"),(delam(.4),"#c05a10","delaminated, .4",":"),(delam(.6),"#a01030","delaminated, .6","-.")):
    t=np.linspace(.01,6,500)*B.half(); D=B.deficit(t); D[D<=0]=np.nan; b.semilogy(t/B.half(),D,ls,color=c,lw=1.5,label=l)
b.set_ylim(.01,9); b.set_yticks([.01,.1,1]); b.set_xlim(0,6); b.set_xlabel("time / half time"); b.set_ylabel("1 - rear temperature / final"); b.set_title("(b) what is still missing at the rear",fontsize=9,loc="left"); b.legend(frameon=False,fontsize=7.5,loc="upper center",ncol=2)
fig.tight_layout(); fig.savefig(os.path.join(os.path.dirname(os.path.abspath(__file__)),"..","figures","flash.pdf")); fig.savefig(sys.argv[1],dpi=170) if len(sys.argv)>1 else None; print("peak %.0f MB"%guard())
