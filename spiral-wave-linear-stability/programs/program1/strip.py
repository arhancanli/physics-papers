"""Core certificate (box.py, first program, no borders, ka2=.6, M=32, R1=36, R2=43) on a rectangle of lam0 for one n: the two rectangles beside Omega_1 that part E1O of bstab2 did not reach before its time limit.
Tiles: columns from left to right with side .030(1+2.3(x+.1)), a tile that fails is quartered. In pieces: state in OUT.pkl, line CONT.  usage: strip.py POTS n x0 x1 y0 y1 OUT.log [MINUTES]"""
import sys, os, time, pickle, resource; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from box import *
pot=Pot(sys.argv[1]); n=int(sys.argv[2]); x0,x1,y0,y1=map(float,sys.argv[3:7]); f=sys.argv[7]; tend=time.time()+60*(float(sys.argv[8]) if len(sys.argv)>8 else 1e9); t1=time.time(); pk=f+".pkl"
if os.path.exists(pk): Z=pickle.load(open(pk,"rb"))
else:
    st=[]; x=x0
    while x<x1-1e-12: s=.030*(1+2.3*(x+.1)); w=min(s,x1-x); k=int(np.ceil((y1-y0)/s)); st+=[(x,y0+i*(y1-y0)/k,w,(y1-y0)/k) for i in range(k)]; x+=w
    Z=dict(st=st[::-1],area=0.,nb=0,ns=0,tm=9.,sec=0.,bad=False)
co=Core(pot,n,32,.8,36.,43.); g=open(f,"a")
while Z["st"] and not Z["bad"]:
    if time.time()>tend: Z["sec"]+=time.time()-t1; pickle.dump(Z,open(pk,"wb")); print("CONT %d discs, %d left, MB %.0f"%(Z["nb"],len(Z["st"]),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); sys.exit()
    a,b,p,q=Z["st"].pop(); t=.5*np.hypot(p,q)*(1+1e-9); ok,w=co.run(complex(a+p/2,b+q/2),[t],ka2=.6); print("%s n=%d x=%.7f y=%.7f w=%.7f h=%.7f t=%.5f %s"%("BOX" if ok[0] else "SPLIT",n,a,b,p,q,t,w[0]),file=g,flush=True)
    if ok[0]: Z["nb"]+=1; Z["area"]+=p*q; Z["tm"]=min(Z["tm"],t)
    else: Z["ns"]+=1; Z["bad"]=t<.006; Z["st"]+=[(a+i*p/2,b+j*q/2,p/2,q/2) for i in (0,1) for j in (0,1)]
good=not Z["bad"] and abs(Z["area"]-(x1-x0)*(y1-y0))<1e-8
s="RESULT strip n=%d [%g,%g]x[%.7f,%.7f] ka2=0.6: %d discs, %d split, least radius %.4f, %.0f s: %s"%(n,x0,x1,y0,y1,Z["nb"],Z["ns"],Z["tm"],Z["sec"]+time.time()-t1,"PASS" if good else "FAIL"); print(s,file=g,flush=True); print(s)
