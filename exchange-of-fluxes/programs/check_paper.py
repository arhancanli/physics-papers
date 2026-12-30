# compares numbers printed in the paper with the logs. usage: python3 check_paper.py LOGFOLDER
import os, re, sys
O=sys.argv[1]; H=os.path.dirname(os.path.abspath(__file__)); T=open(os.path.join(H,"..","exchange-of-fluxes.tex")).read(); R=lambda f:open(os.path.join(O,f+".txt")).read(); bad=0
def need(name,value):
    global bad; ok=value in T; bad+=not ok; print("ok  " if ok else "FAIL",name,":",value)
def sci(x): m,e=("%.1e"%x).split("e"); return "$%s\\cdot10^{%d}$"%(m,int(e))
row=r"lam (\d\.\d+) gap_min (\S+) .*?\|Y-Y0\| (\S+) (\S+) .*?\|R1R2-R2R1\| (\S+)"
for d in range(3,8):
    r=[(a,float(g),max(float(x),float(y)),float(c)) for a,g,x,y,c in re.findall(row,R("stability_%d"%d))][1:]
    need("table of Section 6, distance %d"%d,"%d & "%d+" & ".join(sci(z[2]) for z in r)+" & "+"%.2f"%r[-1][1])
x=re.search(r"smallest change of the fermion energy per misplaced plaquette -(\S+)",R("weights_energy")).group(1); need("energy per misplaced plaquette","$%.2f$"%float(x))
g=re.search(r"in stage II (\S+)",R("exchange_hops")).group(1); need("gap in stage II","$%.2f$"%float(g))
for a,b in re.findall(r"distance (\d+) (\d+) ;",R("distances")): need("distances for the transport","$%s$"%a); need("distances for the transport","$%s$"%b)
for a in re.findall(r"real time from (\d+)",R("distances")): need("distances for the real time","$%s$"%a)
print("RESULT check_paper:","NUMBERS AS IN THE PAPER" if not bad else "%d DIFFERENT"%bad)
