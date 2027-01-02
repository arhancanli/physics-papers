"""Figure 2 of the paper (not part of the proof; needs matplotlib).  usage: python3 map.py OUT.pdf
Left: the plane (a,b); every rectangle of the covering is drawn (grey: excluded by a node that needs one-electron levels only, blue: by a node with a two-electron function);
dots: the 146 arrangements with a certified lower bound z of the energy, colour: z minus the certified upper bound -1.343606 at the triangle.
Right: the same lower bounds, and the energies of the trial functions (upper bounds, floating point) where they were computed, against the length a+b."""
import json, os, sys
import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import PolyCollection
from matplotlib.colors import LogNorm
H=os.path.dirname(os.path.abspath(__file__))+"/../programs/records/"; L=json.load(open(H+"cover.json")); N=L["nodes"]; ET=-1.343606; best={}
for r in map(json.loads,open(H+"B.jsonl")):
    k=(r["ia"],r["ib"])
    if r["ok"] and r["z"]>best.get(k,{"z":-99})["z"]: best[k]=r
plt.rcParams.update({"font.size":8,"font.family":"serif","mathtext.fontset":"cm","pdf.fonttype":42})
fig,(ax,bx)=plt.subplots(1,2,figsize=(7.4,3.4),gridspec_kw=dict(width_ratios=[1.25,1],wspace=.5))
for two,c in ((0,"#c9c9c9"),(1,"#a9c9ec")):
    ax.add_collection(PolyCollection([[(r[0],r[2]),(r[1],r[2]),(r[1],r[3]),(r[0],r[3])] for r in L["rects"] if (N[r[4]][2]>0)==two],facecolors=c,edgecolors=c,linewidths=.05))
ax.fill([.125,21,21],[.125,21,.125],color="white",zorder=2); ax.plot([.125,20],[.125,20],color="black",lw=.7,zorder=3)
ax.fill_between([.1,30],[20,20],[30,30],facecolor="none",edgecolor="#888888",hatch="////",lw=0,zorder=2.5); ax.fill_between([.1,.125],[.1,.1],[30,30],color="#f2c9b8",lw=0)
z=[best[n[0],n[1]]["z"] for n in N]; s=ax.scatter([n[0]/64 for n in N],[n[1]/64 for n in N],c=[x-ET for x in z],norm=LogNorm(.018,3.7),cmap="plasma_r",s=9,edgecolors="black",linewidths=.25,zorder=4)
ax.set_xscale("log"); ax.set_yscale("log"); ax.set_xlim(.1,27); ax.set_ylim(.115,30); t=[.125,.25,.5,1,2,5,10,20]; f=["1/8","1/4","1/2","1","2","5","10","20"]
ax.set_xticks(t,f); ax.set_yticks(t,f); ax.minorticks_off(); ax.set_xlabel("$a$ (Bohr radii)"); ax.set_ylabel("$b$ (Bohr radii)"); ax.set_title("(a)",fontsize=8,loc="left")
ax.text(1.5,.36,"$a>b$: the same\narrangements",ha="left",fontsize=6.5,zorder=5); ax.text(.16,22.4,"far proton (Section 7)",fontsize=6.5,zorder=6,bbox=dict(fc="white",ec="none",pad=.6))
c=fig.colorbar(s,ax=ax,pad=.02,ticks=[.02,.05,.1,.2,.5,1,2]); c.ax.set_yticklabels(["0.02","0.05","0.1","0.2","0.5","1","2"]); c.ax.minorticks_off(); c.set_label("lower bound minus energy at the triangle (hartree)",fontsize=6.8)
x=[(n[0]+n[1])/64 for n in N]; u=[(q,best[n[0],n[1]]["up"]) for q,n in zip(x,N) if best[n[0],n[1]].get("up")]
bx.scatter([q for q,_ in u],[v for _,v in u],s=9,facecolors="none",edgecolors="#c0392b",linewidths=.6,label="energy of a trial function")
bx.scatter(x,z,s=9,color="#1f4e79",linewidths=0,label="certified lower bound"); bx.axhline(ET,color="#1b7837",lw=1.1); bx.text(29.5,ET-.0065,"triangle: energy at most $-1.343606$",color="#1b7837",fontsize=6.8,va="top",ha="right")
bx.set_xscale("log"); bx.set_xlim(1.2,42); bx.set_ylim(-1.375,-.9); bx.set_xticks([2,3,5,10,20,40],["2","3","5","10","20","40"]); bx.minorticks_off(); bx.set_xlabel("length $a+b$ (Bohr radii)"); bx.set_ylabel("energy (hartree)"); bx.legend(fontsize=6.5,loc="upper right",frameon=True,framealpha=1,edgecolor="none",handletextpad=.2); bx.set_title("(b)",fontsize=8,loc="left")
fig.savefig(sys.argv[1],bbox_inches="tight",pad_inches=.03); print("bounds drawn in (b):",sum(-1.375<v<-.9 for v in z),"of",len(z),"; smallest lower bound %.5f"%min(z),"; trial energies",len(u),"lowest %.5f"%min(v for _,v in u))
