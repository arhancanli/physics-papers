#!/usr/bin/env python3
# draws figure.pdf from the stored cell lists. usage: figure.py LOGDIR OUT.pdf      needs matplotlib
import sys, os, glob
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here); D,OUT=sys.argv[1:3]
from evaluate import load, time
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
plt.rcParams.update({"font.size":10,"font.family":"serif","mathtext.fontset":"cm"}); fig,ax=plt.subplots(figsize=(6.2,4.1)); S=[.001*10**(i/16) for i in range(0,22)]
for pat,lab,st in (("ex.txt",r"example trap","k--"),("1_*.txt",r"$0.10\leq q\leq0.20$","C0-"),("2_*.txt",r"$0.20\leq q\leq0.25$","C2-"),("3_*.txt",r"$0.25\leq q\leq0.30$","C1-"),("4_*.txt",r"$0.30\leq q\leq0.40$","C3-")):
    C=[load(sorted(glob.glob(os.path.join(D,p+pat+"*"))))[0] for p in "AB"]; ax.loglog([100*s for s in S],[min(min(time(n,r,cu*s*s*(1+1e-12))[0] for _,n,cu,_v,r in c) for c in C) for s in S],st,label=lab)
ax.set_xlabel("displacement at rest, per cent of the ion distance"); ax.set_ylabel("certified number of rf periods"); ax.set_xlim(.1,2.1); ax.set_ylim(1,1e25); ax.legend(frameon=True,framealpha=1,edgecolor='white',fontsize=9); ax.grid(alpha=.3)
for sec,lab in ((1/30e6*3e7,"1 s"),(86400*3e7/1,"1 day"),(3.156e7*3e7,"1 year"),(3.156e7*3e7*1e6,r"$10^6$ years")):
    y=sec if lab!="1 s" else 3e7; ax.axhline(y,color="0.75",lw=.7,zorder=0); ax.text(2.18,y,lab+" at 30 MHz",va="center",fontsize=8,clip_on=False)
ax.set_xticks([.1,.2,.5,1,2]); ax.set_xticklabels(["0.1","0.2","0.5","1","2"]); ax.minorticks_off(); fig.tight_layout(); fig.savefig(OUT,metadata={"CreationDate":None}); print("RESULT figure")
