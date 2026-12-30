#!/usr/bin/env python3
# Theorem A for a whole band of linear Paul traps, cell by cell.
# usage: region.py A|B OUT BAND part parts      BAND: 1 2 3 4 (q bands of the paper) or ex (example trap)       needs the environment variable BINDIR (compiled programs)
# region: q0<=q<=q1, k0 q^2<=a_z<=k1 q^2, |a_x-a_y|<=0.08 q^2, |q_z|<=1e-4
# A cell is a box in (q,a_z) times 0<=delta<=0.04 q^2 (a_x=-a_z/2+delta, a_y=-a_z/2-delta; delta<0 by the symmetry x<->y, t->t+pi/2).
# One line per cell: CELL q0 q1 a0 a1 n N cu X cv Y | E |u| kap R | ...  with H2 <= (sqrt(cu)|u|+sqrt(cv)|u'|)^2 at every rf phase, and on H2<=E: |J-H2|<=kap E, |dJ/dt|<=R.
# Lines already in OUT are not computed again; stops with exit code 75 when a program refuses to start.
import sys, os, re, subprocess
from fractions import Fraction as Fr
os.environ["MODES"]="3"; sys.dont_write_bytecode=True
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here)
from guard import guard; guard()
BANDS={"1":("0.1","0.2",18,"0.0125","0.1",14,12),"2":("0.2","0.25",6,"0.0125","0.1",14,11),"3":("0.25","0.3",6,"0.0125","0.1",14,9),"4":("0.3","0.4",12,"0.0125","0.1",14,7),"ex":("0.228","0.232",1,"0.052","0.054",1,12)}
prog,out,band,part,parts=sys.argv[1:6]; part,parts=int(part),int(parts); ql,qh,Nq,kl,kh,Na,n=BANDS[band]
binary=os.path.join(os.environ["BINDIR"],"nfball" if prog=="A" else "b_normal"); RS=[.01*1.05**i for i in range(64)]   # energies E=1.5 a_z r^2
def grid(a,b,N,dig): # rational grid, geometric, exact end points
    g=[Fr(round(float(a)*(float(b)/float(a))**(i/N)*10**dig),10**dig) for i in range(N+1)]; g[0],g[-1]=Fr(a),Fr(b); assert all(x<y for x,y in zip(g,g[1:])); return g
def cells():
    Q=grid(Fr(ql),Fr(qh),Nq,6)
    for q0,q1 in zip(Q,Q[1:]):
        a,b=Fr(kl)*q0*q0,Fr(kh)*q1*q1; r,s=float(a)**.5,float(b)**.5; A=[a]+[Fr(round((r+(s-r)*i/Na)**2*10**10),10**10) for i in range(1,Na)]+[b]
        for a0,a1 in zip(A,A[1:]): yield q0,q1,a0,a1
def dec(x): return "%.17g"%float(x)
def box(q0,q1,a0,a1): # centre and half width (rounded up) of az, ax, ay, q
    up=lambda x: float(x)*(1+1e-9)+1e-15
    azc=float((a0+a1)/2); azw=up(max(Fr(azc)-a0,a1-Fr(azc))/Fr(azc))
    d=Fr(4,100)*q1*q1; xc,yc=float(-(a0+a1)/4+d/2),float(-(a0+a1)/4-d/2); w=up((a1-a0)/4+d/2)
    qc=float((q0+q1)/2); qw=up((max(Fr(qc)-q0,q1-Fr(qc))+Fr(1,10000))/Fr(qc))
    return [dec(x) for x in (azc,azw,xc,w,yc,w,qc,qw)]+["1e-4"]
def main():
    if prog=="A": import floquet_iv as F
    else: import b_floquet as F
    done=set()
    if os.path.exists(out):
        for l in open(out):
            v=l.split()
            if v and v[0]=="CELL": done.add(tuple(v[1:5]))
    inp=out+".in"; f=open(out,"a"); cnt=0
    for i,c in enumerate(cells()):
        if i%parts!=part or tuple(map(str,c)) in done: continue
        b=box(*c)
        if prog=="A": a,rho,R=F.data(3,*b); F.write(inp,3,a,rho,R); cu,cv=F.starts(R); cmd=[binary,inp,str(n),"3"]
        else: cu,cv=F.run(inp,*b); cmd=[binary,inp,str(n),"3","0"]
        Es=[1.5*float(c[3])*r*r*(1+1e-12) for r in RS]; r=subprocess.run(cmd+["%.17g"%e for e in Es],capture_output=True,text=True).stdout
        if "REFUSED" in r: print("STOPPED at cell",i,r.strip()); return 75
        if not re.search(r"RESULT \w+ n=%d OK"%n,r): f.write("BAD %d %s %s\n"%(i," ".join(map(str,c)),r.strip()[-80:].replace("\n"," "))); f.flush(); continue
        rows=[]
        for l in r.split("\n"):
            m=re.match(r"E \S+ : \|u\|<= (\S+)\s+kappa\S* <= ([^*\s]+)\S*\s+\|dJ/dt\| <= (\S+) ",l)
            if m: rows.append([float(x)*(1+2e-4) for x in m.groups()])
        # energies whose ball |u| is too large are left out by the programs: they are the last ones
        assert 40<=len(rows)<=len(RS)
        f.write("CELL %s n %d cu %.6g cv %.6g | %s\n"%(" ".join(map(str,c)),n,cu*(1+1e-5),cv*(1+1e-5)," | ".join("%r %.6g %.6g %.6g"%(e,*x) for e,x in zip(Es,rows)))); f.flush(); cnt+=1
    if os.path.exists(inp): os.remove(inp)
    print("RESULT region",prog,"band",band,"part",part,"of",parts,"complete, new cells",cnt); return 0
if __name__=="__main__": sys.exit(main())
