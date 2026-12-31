"""Large n (96..240): sources in r<RB-3, RB=n/4.9, are treated by the energy estimate (l^2=n^2/r^2>=24), the core certificate starts at r=RB-6.  usage: coverh.py POTS N0 N1 STEP OUTDIR"""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cover import *
pot=Pot(sys.argv[1]); o=sys.argv[5]; os.makedirs(o,exist_ok=True); ns=list(range(int(sys.argv[2]),int(sys.argv[3])+1,int(sys.argv[4]))); k=0
for n in ns:
    t0=time.time(); rin=max(2.,np.floor(2*(n/4.9-6))/2)
    if rin>=R1: k+=1; print("RESULT coverh n=%d no core needed: PASS"%n); continue
    with open("%s/h%03d.log"%(o,n),"w") as g: r=cover(Core(pot,n,M,ETA,R1,R2,rin=rin),g,n,c=.25)
    k+=r[0]; print("RESULT coverh n=%d rin=%g: %d discs, %d split, least radius %.4f, %.0f s: %s"%(n,rin,r[1],r[2],r[4],time.time()-t0,"PASS" if r[0] else "FAIL"),flush=True)
print("RESULT coverh part %d..%d step %d: %d of %d: %s"%(ns[0],ns[-1],int(sys.argv[4]),k,len(ns),"PASS" if k==len(ns) else "FAIL"))
