"""n=0 and n=1: region near the eigenvalues with borders (part B), the rest of the strip without (part O).  usage: cover01.py POTS BORDERS n B|O OUTDIR
B rectangle: [-.13,.28]x[y0,y1] (margin .03 around the region where det S is studied), O: rest of [-.1,12]x[|Im|<=om/2] outside [-.1,.25]x[Y0,Y1]. n=0: Im>=0 only (complex conjugation)."""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from cover import *
pot=Pot(sys.argv[1]); n=int(sys.argv[3]); kind=sys.argv[4]; o=sys.argv[5]; os.makedirs(o,exist_ok=True); h=pot.om/2+1e-6; t0=time.time(); Y0,Y1=(0.,.3) if n==0 else (-.35,.3); lo=0. if n==0 else -h
g=open("%s/n%d%s.log"%(o,n,kind),"w"); res=[]
if kind=="B":
    co=Core(pot,n,M,ETA,R1,R2,border=borders(sys.argv[2],n),wphi=8.); res.append(cover(co,g,n,-.13,.28,Y0-(.03 if n else 0.),Y1+.03,c=.035 if n==0 else .05))
else:
    co=Core(pot,n,M,ETA,R1,R2)
    for r in ([(.25,XB,lo,h,.03),(-.1,.25,Y1,h,.045)]+([(-.1,.25,lo,Y0,.045)] if n else [])): res.append(cover(co,g,n,*r[:4],c=r[4])); print("RESULT piece",r,res[-1],flush=True)
print("RESULT cover01 n=%d %s: %d discs, %d split, least radius %.4f, %.0f s: %s"%(n,kind,sum(r[1] for r in res),sum(r[2] for r in res),min(r[4] for r in res),time.time()-t0,"PASS" if all(r[0] for r in res) else "FAIL"))
