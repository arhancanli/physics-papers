"""Covering of the rectangle [x0,x1]x[y0,y1] of lam0 by discs with the tail certificate tail3.py (one class for all n>=0, l=n/r<=4.85, r>=29): in every rectangle the centre is certified and q2(t)<=QQ on the disc through its corners.
Works in pieces: after MINUTES it saves its state in OUT.pkl and ends with the line CONT; the same command goes on.
usage: tailcover.py SER x0 x1 y0 y1 GUESS OUT.log [MINUTES]   (GUESS: first radius)   or   tailcover.py SER control"""
import sys, os, time, pickle, resource; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from tail3 import *
QQ=.5; ser=np.load(sys.argv[1]); t0=time.time()
if sys.argv[2]=="control":                                 # without the weight (eta=0) lam0=0 lies in the spectrum of the wave train: there is a pole on the line and the program has to refuse
    T=Tail(ser,eta=0.,sg=1.4)
    try: o=T.certify(0j); bad=T.radius(o,QQ)>0; print("q",o["q"][:2])
    except AssertionError as e: bad=False; print("refused: discs without poles around the line get too small (pole on or next to the line)",e)
    except np.linalg.LinAlgError: bad=False; print("refused: singular matrix")
    print("RESULT tail control: %s"%("FAIL" if bad else "PASS")); sys.exit()
T=Tail(ser); X0,X1,Y0,Y1,g=map(float,sys.argv[2:7]); f=sys.argv[7]; tend=t0+60*(float(sys.argv[8]) if len(sys.argv)>8 else 1e9)
if os.path.exists(f+".pkl"): Z=pickle.load(open(f+".pkl","rb"))
else: Z=dict(x=X0,g=g,w=None,st=[],rm=9.,nb=0,ns=0,area=0.,Am=0.,qm=0.,fail=False,sec=0.)
out=open(f,"a"); last=0.; new=0
def say(s): print(s,file=out,flush=True); print(s,flush=True)
while not Z["fail"]:
    if not Z["st"]:
        if Z["w"] is not None: Z["x"]+=Z["w"]; Z["g"]=min(Z["rm"]*1.04+.02*Z["w"],2.4); Z["w"]=None
        if Z["x"]>=X1-1e-12: break
        k=max(1,int(np.ceil((Y1-Y0)/(1.6*Z["g"])))); h=(Y1-Y0)/k; Z["w"]=min(2*np.sqrt(max(Z["g"]**2-h*h/4,1e-6))*.985,X1-Z["x"]); Z["rm"]=9.; Z["st"]=[(Z["x"],Y0+i*h,Z["w"],h) for i in range(k)]
    a,b,p,q=Z["st"][-1]; c=complex(a+p/2,b+q/2); D=Z.setdefault("parts",{}); tm=Z.setdefault("tm",{})
    for z in T.PARTS:                                      # the six parts of a centre are kept, so a piece can be short
        if z in D: continue
        if new and time.time()+1.1*tm.get(z[:3],1.)>tend: Z["sec"]+=time.time()-t0; pickle.dump(Z,open(f+".pkl","wb")); print("CONT %d discs so far, parts %s, MB %.0f"%(Z["nb"],{x:round(y) for x,y in tm.items()},resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); sys.exit()
        D[z]=T.part(c,z); new+=1; tm[z[:3]]=D[z]["sec"]
    Z["st"].pop(); t=.5*np.hypot(p,q)*(1+1e-9); o=T.certify(c,D); Z["parts"]={}; r=T.radius(o,QQ); ok=r>=t and o["res"]<1e-9; last=o["time"]
    say("%s x=%.6f y=%.6f w=%.6f h=%.6f t=%.4f radius %.4f q %s low %.3f leak %.3f com %.4f A %.2f %.2f nodes %s res %.0e %.0f s"%("BOX" if ok else "SPLIT",a,b,p,q,t,r,np.round(o["q"],3).tolist(),o["low"],o["leak"],o["com"][0],o["A"][0],o["A"][1],o["nodes"],o["res"],last)); Z["rm"]=min(Z["rm"],r if ok else r*.95)
    if ok: Z["nb"]+=1; Z["area"]+=p*q; Z["Am"]=max(Z["Am"],o["A"][0]+t*o["A"][1]); Z["qm"]=max(Z["qm"],T.q2(o,t))
    else:
        Z["ns"]+=1; Z["fail"]=r<.02; Z["st"]+=[(a+i*p/2,b+j*q/2,p/2,q/2) for i in (0,1) for j in (0,1)]
good=not Z["fail"] and abs(Z["area"]-(X1-X0)*(Y1-Y0))<1e-7*(X1-X0)
say("RESULT tailcover [%g,%g]x[%.7f,%.7f]: %d discs, %d split, q2<=%.4f, |A|<=%.2f, %.0f s: %s"%(X0,X1,Y0,Y1,Z["nb"],Z["ns"],Z["qm"],Z["Am"],Z["sec"]+time.time()-t0,"PASS" if good else "FAIL"))
