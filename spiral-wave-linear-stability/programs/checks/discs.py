"""Computes a few discs of the core again: for each program the discs of the logs that lie at the left edge re la_0=-1/10 for n=2, 47, 95 (one for each n), with the programs of this folder. usage: discs.py LOGS DATA PYTHON"""
import sys, os, glob, re, subprocess, time
L,D,PY=sys.argv[1:4]; H=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); ok=True; env=dict(os.environ,PYTHONPATH=H+"/program1:"+H+"/program2")
for prog,pat in (("program1","BOX"),("program2","TILE")):
    for n in (2,47,95):
        T=[]
        for f in glob.glob(L+"/"+prog+"/core/C1/**/*.log",recursive=True):
            for l in open(f):
                z=l.split()
                if z and z[0]==pat and z[1]=="n=%d"%n: T.append([float(a.split("=")[-1]) for a in z[2:7]])
        T=sorted(t for t in T if t[0]<-.0999); x,y,w,h,t=T[len(T)//2]; c="%.7f%+.7fj"%(x+w/2,y+h/2); t0=time.time()
        a=[H+"/program1/box.py",D+"/pots44.npz",str(n),c,"32",".8","36","43","%.6f"%t] if prog=="program1" else [H+"/program2/core2.py",D+"/sol.npz",str(n),c,"32","%.6f"%t]
        r=subprocess.run([PY,"-B"]+a,capture_output=True,text=True,env=env); good="REFUSED" not in r.stdout and bool(re.search(r"\[ *True\]",r.stdout)); ok&=good; print("%s n=%d disc %s radius %.5f (of %d at the edge): %s, %.0f s"%(prog,n,c,t,len(T),"holds" if good else "NOT PROVED "+r.stdout[-300:]+r.stderr[-300:],time.time()-t0),flush=True)
print("RESULT discs: %s"%("PASS" if ok else "FAIL"))
