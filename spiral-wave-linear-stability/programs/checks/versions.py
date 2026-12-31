"""Compares the versions of box.py that produced the stored logs (programs/as_run) with the present one: matrices of the disk and of four cells, and the results for seven radii, for one disc of each kind of run. usage: versions.py PROGRAMS_FOLDER DATA"""
import sys, gc, hashlib, importlib.util, numpy as np, resource
P=sys.argv[1]; D=sys.argv[2]; sys.path.insert(0,P+"/program1")
def load(f,n): s=importlib.util.spec_from_file_location(n,f); m=importlib.util.module_from_spec(s); s.loader.exec_module(m); return m
V={"3b878e":load(P+"/as_run/box_3b878e.py","b1"),"e79af3":load(P+"/as_run/box_e79af3.py","b2"),"9d024d":load(P+"/as_run/box_9d024d.py","b3"),"now":load(P+"/program1/box.py","b4")}
ok=True; ts=[.012,.025,.05,.1,.15,.2,.3]; H=lambda q: [hashlib.sha256(np.ascontiguousarray(x).tobytes()).hexdigest() for x in q]
def cmp(name,old,n,l0,ka2,kw,run_kw):
    global ok; r={}; m={}
    for v in (old,"now"):
        B=V[v]; co=B.Core(B.Pot(D+"/pots44.npz"),n,32,.8,36.,43.,**(kw(B) if kw else {})); c0=getattr(co,"c0",-1); q=[H(co.disc(l0)[:4])] if c0<0 else []; q+=[H(co.cell(c,l0)[:4]) for c in (max(c0,0),30,60,85)]; m[v]=q; a=co.run(l0,ts,ka2=ka2,**run_kw); r[v]=(a[0],[None if x is None else tuple(x[:2]) for x in a[1]]); del co; gc.collect()
    e=m[old]==m["now"]; s=str(r[old])==str(r["now"]); ok&=e and s; print("%-34s %s -> now: matrices bit for bit equal: %s; results for %d radii equal: %s %s"%(name,old,e,len(ts),s,r["now"][0]),flush=True)
cmp("C1 n=6","3b878e",6,-.0455+.1j,.6,None,{}); cmp("C1 n=60","3b878e",60,-.03-.4j,.6,None,{})
cmp("C2 n=1 (E1O)","e79af3",1,.4+.3j,.6,None,{}); cmp("C2 n=1 (strips)","9d024d",1,-.05-.5j,.6,None,{})
cmp("C3 n=100","e79af3",100,.2+.1j,.6,lambda B: dict(rin=14.),{})
cmp("C4 n=0, border, w=.03","9d024d",0,.1+.1j,.4,lambda B: dict(border=B.borders(D+"/borders.npz",0),wphi=8.),dict(swt=.03)); cmp("C4 n=1, border, w=.02","9d024d",1,.1+.1j,.4,lambda B: dict(border=B.borders(D+"/borders.npz",1),wphi=8.),dict(swt=.02))
print("RESULT versions of box.py: %s, peak %d MB"%("PASS" if ok else "FAIL",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
