"""Region around the known eigenvalues with borders AND a bound for the unknowns s: |s|<=sqrt(ka2)/swt*|source|.  usage: coverS.py POTS BORDERS n KA2 SWT OUTDIR part parts [MINUTES]   (in pieces: state in OUTDIR/S*.pkl; CONT)
n=0: [-.1,.25]x[0,.3] (conjugation), n=1: [-.1,.25]x[-.35,.3]; the discs pass over the edge."""
import sys, os, time, pickle, resource; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from box import *
pot=Pot(sys.argv[1]); n=int(sys.argv[3]); KA2,SW=float(sys.argv[4]),float(sys.argv[5]); o=sys.argv[6]; os.makedirs(o,exist_ok=True); i0,k0=(int(sys.argv[7]),int(sys.argv[8])); tend=time.time()+60*(float(sys.argv[9]) if len(sys.argv)>9 else 1e9); Y0,Y1=(0.,.3) if n==0 else (-.35,.3); t0=time.time()
h=(Y1-Y0)/k0; Y0,Y1=Y0+i0*h,Y0+(i0+1)*h; co=Core(pot,n,32,.8,36.,43.,border=borders(sys.argv[2],n),wphi=8.); g=open("%s/S%d_%d.log"%(o,n,i0),"a"); pk="%s/S%d_%d.pkl"%(o,n,i0); s=.045; nx,ny=int(np.ceil(.35/s)),int(np.ceil(h/s)); st=[(-.1+.35*i/nx,Y0+h*k/ny,.35/nx,h/ny) for i in range(nx) for k in range(ny)]; area=0.; nb=ns=0; ok_=True; tm=9.; sec=0.
if os.path.exists(pk): st,area,nb,ns,tm,sec=pickle.load(open(pk,"rb"))
t1=time.time()
while st:
    if time.time()>tend: pickle.dump((st,area,nb,ns,tm,sec+time.time()-t1),open(pk,"wb")); print("CONT %d discs, %d left, MB %.0f"%(nb,len(st),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); sys.exit()
    a,b,p,q=st.pop(); t=.5*np.hypot(p,q)*(1+1e-9); ok,f=co.run(complex(a+p/2,b+q/2),[t],ka2=KA2,swt=SW); print("%s %.5f %.5f %.5f %.5f t=%.5f %s"%("BOX" if ok[0] else "SPLIT",a,b,p,q,t,f[0]),file=g,flush=True)
    if ok[0]: nb+=1; area+=p*q; tm=min(tm,t)
    else:
        ns+=1
        if t<.006: ok_=False; break
        st+=[(a+i*p/2,b+k*q/2,p/2,q/2) for i in (0,1) for k in (0,1)]
print("RESULT coverS n=%d part %d/%d ka2=%g swt=%g: |s|<=%.1f |source|; %d discs, %d split, least radius %.4f, %.0f s: %s"%(n,i0,k0,KA2,SW,np.sqrt(KA2)/SW,nb,ns,tm,sec+time.time()-t1,"PASS" if ok_ and abs(area-.35*h)<1e-9 else "FAIL"))
