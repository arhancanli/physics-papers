#!/usr/bin/env python3
# compares the numbers printed in the paper with the outputs in a folder. usage: compare.py DIR [TEX]     last line RESULT compare OK or FAILED
import sys, os, re
D=sys.argv[1]; TEX=sys.argv[2] if len(sys.argv)>2 else os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"ion-crystal-paul-trap.tex")
s=open(TEX).read(); bad=[]; count=0
def ck(name,ok):
    global count
    count+=1
    if not ok: bad.append(name); print("NOT CONFIRMED:",name)
def num(x):
    m=re.match(r"\$?([\d.]+)\\cdot10\^\{(-?\d+)\}\$?",x.strip()); return float(m.group(1))*10**int(m.group(2)) if m else float(x.strip().strip("$"))
LOG={p:open(os.path.join(D,"table_%s.log"%p)).read() for p in "AB"}
def block(p,head): t=LOG[p].split("== program %s "%p); return next(b for b in t if b.startswith(head+"\n"))
def entry(p,head,kind,x): m=re.search(r"^%s +%.3f +N >= (\S+) +\|u\| <= (\S+)"%(kind,x),block(p,head),re.M); return float(m.group(1)),float(m.group(2))
def consts(p,head): m=re.search(r"degree (\d+) cells .*bad 0 cover COMPLETE \| H2 <= \((\S+) q \|u\| \+ (\S+) \|u'\|\)\^2 \| size of a displacement 0.01 at rest <= (\S+) \| displacement of size 0.01 >= (\S+)",block(p,head)); return [float(x) for x in m.groups()]
Q=[("1","0.1","0.2"),("2","0.2","0.25"),("3","0.25","0.3"),("4","0.3","0.4")]; H=["band %s q %s to %s kappa 0.0125 0.1"%b for b in Q]+["example"]
def rows(label):
    t=s[s.index(r"\label{%s}"%label):]; t=t[t.index(r"\midrule")+8:t.index(r"\bottomrule")].replace(r"\midrule",""); return [[c.strip() for c in r.split("&")] for r in t.replace("\n"," ").split(r"\\") if "&" in r]
R=rows("tab:times"); ck("table 1 has five rows",len(R)==5)
for r,h in zip(R,H):
    for p in "AB": ck("degree "+h,consts(p,h)[0]==float(r[1]))
    for c,(kind,x) in zip(r[2:],(("displacement",.001),("displacement",.003),("displacement",.01),("energy",.01),("energy",.03),("energy",.05))):
        N,Dd=c.rstrip(")").split(r"\;(")
        for p in "AB": a,b=entry(p,h,kind,x); ck("table 1, %s, %s %g, program %s: %s"%(h,kind,x,p,c),num(N)<=a and num(Dd)>=100*b*(1-1e-9))
R=rows("tab:starts"); K=["0.0125 0.025","0.025 0.05","0.05 0.1"]; H2=["band %s q %s to %s kappa %s"%(b+(k,)) for b in Q for k in K]+["example"]; ck("table 2 has thirteen rows",len(R)==13)
for r,h in zip(R,H2):
    for p in "AB":
        n,cu,cv,size,disp=consts(p,h); a,b=entry(p,h,"displacement",.01); ck("table 2, %s, program %s"%(h,p),float(r[3])>=size and float(r[4])<=100*disp and num(r[5])<=a and float(r[6])>=100*b*(1-1e-9))
m=re.search(r"\\Hs\\le\\bigl\(\\,([\d.]+)\\;q\\,\\ab u\+([\d.]+)\\,\\ab\{\\dot u\}",s)
for p in "AB":
    for h in H[:4]: c=consts(p,h); ck("bound of the starts",float(m.group(1))>=c[1] and float(m.group(2))>=c[2])
tw=open(os.path.join(D,"twist.log")).read(); M=dict(re.findall(r"program (.): blocks \d+ boxes (\d+) det T' <= -\S+ resonance distance >= [\d.]+ RESULT check_twist OK",tw)); m=re.search(r"\((\d+) boxes in program A, (\d+) in program B\)",s); ck("twist",(M.get("A"),M.get("B"))==m.groups())
t=open(os.path.join(D,"tests.log")).read(); ck("tests complete","RESULT tests done" in t); ck("polynomial",("RESULT compare_j OK" in t)); ck("displacements","violations 0" in t and "RESULT check_starts OK" in t); ck("rate","VIOLATED" not in t and t.count(" OK\n")>=6)
ck("resonance refused",bool(re.search(r"6 beta_x \+ beta_z = 2: SMALL DIVISOR .*RESULT FAIL",t))); ck("beta_y = beta_z found",bool(re.search(r"beta_y = beta_z: RESULT twist_region A FAIL",t)))
print("%d numbers and lines compared, %d not confirmed"%(count,len(bad))); print("RESULT compare","OK" if not bad else "FAILED"); sys.exit(1 if bad else 0)
