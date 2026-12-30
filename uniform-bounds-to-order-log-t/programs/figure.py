# usage: figure.py SUNSET3.csv SUNSET1.csv OUT.pdf      left: computed by sunset.py; right: formulas with all constants set to one
import csv, math, sys
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
plt.rcParams.update({"font.size":9,"font.family":"serif","mathtext.fontset":"cm","pdf.fonttype":42})
rd=lambda f:[[float(x) for x in r] for r in csv.reader(open(f))]
A,B=rd(sys.argv[1]),rd(sys.argv[2]); fig,ax=plt.subplots(1,2,figsize=(6.6,2.6))
for D,lab,st in ((B,"one dimension","s--"),(A,"three dimensions","o-")):
    v=[r[4] for r in D]; ax[0].semilogy([-math.log(r[1]) for r in D],[x/v[0] for x in v],st,color="black" if D is A else "0.5",ms=4,lw=1,label=lab)
ax[0].set_xlabel(r"$|\log T|$"); ax[0].set_ylabel("second derivative (relative)"); ax[0].legend(frameon=False,loc="upper left"); ax[0].set_title("order two",fontsize=9)
J,k=50,0.05; n=list(range(2,101)); l=lambda x: x/math.log(10)
ax[1].plot(n,[l(math.lgamma(m+1)+m*math.log(k)) for m in n],"--",color="0.5",lw=1,label=r"$n!\,J^n|g|^n$"); ax[1].plot(n,[l(m*math.log((J+m)*k/J)) for m in n],"-",color="black",lw=1,label=r"$(J+n)^n|g|^n$")
ax[1].axvline(J,color="0.7",lw=.8,ls=":"); ax[1].text(J+1,17,r"$n=J$",fontsize=8); ax[1].axhline(0,color="0.8",lw=.6); ax[1].set_ylim(-110,40); ax[1].set_xlabel(r"order $n$"); ax[1].set_ylabel(r"$\log_{10}$ of the bound"); ax[1].legend(frameon=False,loc="lower left",fontsize=8)
ax[1].set_title(r"$J=50$, $|g|J=1/20$",fontsize=9); fig.tight_layout(); fig.savefig(sys.argv[3],metadata={"CreationDate":None,"ModDate":None}); print("RESULT OK")
