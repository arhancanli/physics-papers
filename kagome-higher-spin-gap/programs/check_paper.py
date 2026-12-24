# check_paper.py PAPER.tex LOGDIR [control] : numbers of the paper against the logs. With "control" one number of the paper is changed and the comparison has to fail.
import re,sys,os,math
from fractions import Fraction as Q
tex=open(sys.argv[1]).read(); L=sys.argv[2]; t=" ".join(tex.split()); ctl="control" in sys.argv
if ctl: assert "$0.690$" in t; t=t.replace("$0.690$","$0.680$")
rd=lambda f:open(os.path.join(L,f)).read(); bad=0; n=0
def need(s,what):
    global bad,n
    n+=1
    if s not in t: bad+=1; print("NOT IN THE PAPER:",what,s)
up=lambda x,k:math.ceil(x*10**k-1e-9)/10**k; dn=lambda x,k:math.floor(x*10**k+1e-9)/10**k
S={6:"5/2",7:"3",8:"7/2",9:"4",10:"9/2",11:"5"}
for d in range(6,12):
    b=rd("blocks_one_d%d.log"%d); lo,hi=map(int,re.search(r"ratio in \[(\d+),(\d+)\]/10000",b).groups()); f=1-Q(lo,hi); ty=len(set(re.findall(r"^RESULT d \d+ lambda (\S+) flux",b,re.M)))
    mx=max(map(float,re.findall(r"max (\S+) min",b))); mn=min(map(float,re.findall(r"min (\S+) largest",b)))
    need("$%s$&$%d$&blocks, $%d$ types&$[%.4f,%.4f]$&$%.4f$&$%.3f$&$%.5f$, $%.5f$"%(S[d],d,ty,lo/1e4,hi/1e4,up(float(f),4),up(float(31*f),3),dn(mn,5),up(mx,5)),"row d = %d"%d)
b="".join(rd("blocks_one_d%d.log"%d) for d in range(6,12)); sh=max(map(float,re.findall(r"shift (\S+) smallest",b))); pv=min(map(float,re.findall(r"smallest pivot (\S+) positive",b)))
need("the smallest pivot is $%.2f$, and the largest shift is $%.4f$"%(dn(pv,2),up(sh,4)),"pivot and shift"); need("The largest block has the size $%d$"%max(map(int,re.findall(r"size (\d+) ratio",b))),"largest block"); need("In all $%d$ cases ($210$ types"%len(re.findall(r"ratio in",b)),"cases")
a=rd("norm_two.log")
for s,k in (("$2/63$&$62/63$","d = 10, n closed, flux any: eta = 1/62"),("$2/81$&$62/81$","all d >= 12, n closed, flux any: eta = 1/80"),("$\\eta_0=1/14$&$2/15$&$4$&$4.67<5$&$0.694$","d = 10, nothing closed, flux (1, 1, 1): eta = 1/14"),("$\\eta_0=1/18$&$2/19$&$4$&$3.69<5$&$0.694$","d = 11, nothing closed, flux any: eta = 1/18"),("$\\eta_0=1/28$&$2/29$&$2$&$2.28<3$&$0.815$","all d >= 12, nothing closed, flux any: eta = 1/28")):
    need(s,k); n+=1; l=[x for x in a.split("\n") if x.startswith(k)]
    if not l or not l[0].endswith("proved"): bad+=1; print("NOT PROVED:",k)
need("$\\norm{K_T}\\le%.3f$ for all $d\\ge12$"%up(float(re.search(r"all d >= 12, hexagon: norm of rho/2 - 1 <= (\S+):",a)[1]),3),"hexagon")
v={k:re.search(k+r".*weighted row sum/eps = (\S+)",rd("norm_one.log"))[1] for k in ("patch d = 10","patch all d >= 12")}; w={k:re.search(k+r".*eta = 1/62, weighted row sum / eta = (\S+),",a)[1] for k in ("d = 10, n closed","all d >= 12, n closed")}; n+=1
if list(v.values())!=list(w.values()): bad+=1; print("the two norm programs differ",v,w)
g=rd("geometry_two.log"); need("$24$, $18$, $36$, $18$ times","geometry"); n+=1
if "{28: 24, 29: 18, 30: 36, 31: 18}" not in g or "{28: 24, 29: 18, 30: 36, 31: 18}" not in rd("geometry_one.log"): bad+=1; print("geometry differs")
need("$31f\\le%.3f$"%up(float(re.search(r"^16 .*31 f = (\S+)",rd("crude_bound.log"),re.M)[1])+5e-4,3),"cruder estimate")
o=rd("overlap_063.log"); lo,hi=map(int,re.search(r"ratio in \[(\d+),(\d+)\]",o).groups()); need("$\\lo=%.4f$, $\\hi=%.4f$, $31f\\le%.3f$"%(lo/1e4,hi/1e4,up(float(31*(1-Q(lo,hi))),3)),"overlap 0.63")
s=rd("strands_all_types.log"); mn=[float(x) for x in re.findall(r"flux 0 min ratio (\S+)",s)]; mxx=[float(x) for x in re.findall(r"flux 0 max ratio (\S+)",s)]; need("it finds $%.6f$ and $%.6f$ for $d=6$, $%.6f$ and $%.6f$ for $d=7$"%(mn[0],1/(2-1/mn[0]) if False else 1/(2-1/mn[0]),mn[1],1/(2-1/mn[1])),"all types at once (the other flux by the identity)")
if os.path.exists(os.path.join(L,"blocks_open_d6.log")):
    for d,K in ((6,Q(4)),(7,Q(3,2)),(8,Q(4)),(9,Q(4))):
        b=rd("blocks_open_d%d.log"%d); lo,hi=map(int,re.search(r"ratio in \[(\d+),(\d+)\]/10000",b).groups()); f0=1-Q(lo,hi); m=re.search(r"ratio in \[(\d+),(\d+)\]/10000",rd("blocks_one_d%d.log"%d)); f=1-Q(int(m[1]),int(m[2]))
        need("&$%g$&$%.2f<%g$&$%.3f$"%(float(K),up(float(f0*(31+K)),2),float(1+K),up(float(f*(31+K)),3)),"(C0) d = %d"%d)
print("RESULT check_paper%s: %d comparisons, %d differ"%(" (control)" if ctl else "",n,bad),"OK" if (bad==0)!=ctl else "FAIL"); sys.exit((bad==0)==ctl)
