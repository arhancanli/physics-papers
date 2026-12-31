"""Covering of the strip XA<=Re lam0<=XB, |Im lam0|<=om/2 (lam=lam0+i om n) by discs with the core certificate, for each n in a list.
usage: cover.py POTS.npz N0 N1 STEP OUTDIR [minutes]  -> one line per rectangle, RESULT line per n. Finished n are skipped at a restart."""
import sys, os, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from box import *
XA,XB,KA2,ETA,M,R1,R2=-.1,12.,.6,.8,32,36.,43.
def cover(core,out,n,x0=XA,x1=XB,y0=None,y1=None,c=.075,tend=9e99):
    om=core.pot.om; y0=-om/2-1e-6 if y0 is None else y0; y1=om/2+1e-6 if y1 is None else y1; x=x0; nb=nf=0; area=0.; tm=9e9; bad=False
    while x<x1-1e-12 and not bad:
        w=min(2**.5*c*(1+2.3*(x-XA)),x1-x); k=max(1,int(np.ceil((y1-y0)/w))); h=(y1-y0)/k; st=[(x,y0+i*h,w,h) for i in range(k)]; f0=nf
        while st:
            if time.time()>tend: return False,nb,nf,area,tm,"time"
            a,b,p,q=st.pop(); t=.5*np.hypot(p,q)*(1+1e-9); ok,f=core.run(complex(a+p/2,b+q/2),[t],ka2=KA2)
            if ok[0]: nb+=1; area+=p*q; tm=min(tm,t); print("BOX n=%d x=%.6f y=%.6f w=%.6f h=%.6f t=%.5f"%(n,a,b,p,q,t),file=out,flush=True)
            else:
                nf+=1; print("SPLIT n=%d x=%.6f y=%.6f w=%.6f h=%.6f t=%.5f at cell %s"%(n,a,b,p,q,t,f[0][:2]),file=out,flush=True)
                if t<.012: bad=True; break
                st+=[(a+i*p/2,b+j*q/2,p/2,q/2) for i in (0,1) for j in (0,1)]
        c=c*(1.12 if nf==f0 else .85); x+=w
    return (not bad and abs(area-(x1-x0)*(y1-y0))<1e-6*(x1-x0)),nb,nf,area,tm,"" 
if __name__=="__main__":
    pot=Pot(sys.argv[1]); o=sys.argv[5]; os.makedirs(o,exist_ok=True); tend=time.time()+60*float(sys.argv[6]) if len(sys.argv)>6 else 9e99; allok=True; c0=.07; cnt=0; ns=list(range(int(sys.argv[2]),int(sys.argv[3])+1,int(sys.argv[4])))
    for n in ns:
        t0=time.time(); fn="%s/n%03d.log"%(o,n)
        if os.path.exists(fn) and "PASS" in open(fn).read().split("RESULT")[-1]: cnt+=1; continue
        with open(fn,"w") as g:
            r=cover(Core(pot,n,M,ETA,R1,R2),g,n,c=c0*(1+n/60.),tend=tend); line="RESULT cover n=%d Re [%g,%g] ka2=%g eta=%g M=%d R1=%g R2=%g: %d discs, %d split, least radius %.4f, %.0f s: %s"%(n,XA,XB,KA2,ETA,M,R1,R2,r[1],r[2],r[4],time.time()-t0,"PASS" if r[0] else "FAIL "+r[5]); print(line,file=g); print(line,flush=True)
        allok&=r[0]; cnt+=r[0]
        if r[5]=="time": break
    print("RESULT cover part n=%d..%d step %d: %d of %d values of n: %s"%(ns[0],ns[-1],int(sys.argv[4]),cnt,len(ns),"PASS" if cnt==len(ns) else "FAIL"))
