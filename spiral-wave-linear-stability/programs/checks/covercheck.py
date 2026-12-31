"""Check of ALL coverings of the core certificates from the logs (geometry only; no matrix is computed again): for each program and each n the passed tiles must cover the closed region, holes wider than 3e-5 (printed digits) are found,
and the printed radius must reach the corners of the tile. No other program of this folder is imported. First the inputs: sol.npz, pots44.npz, borders.npz in DATA must belong to omega_c and to the complete list of cells, and, if LOGS contains
INPUTS_OF_THE_RUNS.txt, every run must have used exactly these files. Controls at the end: a tile taken away, another omega, a cell left out must be found.
Also the coverings of the tail (strip [-.1,12]x[-.68302,.68302] of lam0) are checked, with the largest value of q_2.
usage: covercheck.py LOGS DATA     LOGS/program{1,2}/core/{C1,C2,C3,C4}/..., LOGS/program{1,2}/tail/...   (files of C2, C4: the name, or the name of the folder, begins with n0_ or n1_)"""
import sys, re, glob, os, hashlib, shutil, tempfile, numpy as np
R,I=sys.argv[1].rstrip("/")+"/",sys.argv[2].rstrip("/"); OMC=1.3660379085573; H=OMC/2; TOL=3e-5; ok=True
def read(prog,row):
    """passed tiles: list of (n, x, y, w, h, t)"""
    o=[]; fs=sorted(f for f in glob.glob(R+prog+"/core/"+row+"/**/*.log",recursive=True))
    if not fs: print("no logs in",prog,row); return o
    for f in fs:
        nm=[int(z.group(1)) for z in (re.match(r"n([01])_",p) for p in os.path.relpath(f,R).split("/")) if z]
        for l in open(f):
            z=l.split()
            if not z or z[0] not in ("BOX","TILE"): continue
            n=nm[-1] if nm else None; q=[]
            for a in z[1:]:
                a=a.split("=")
                if a[0]=="n":
                    if nm and int(a[1])!=nm[-1]: break
                    n=int(a[1]); continue
                try: q.append(float(a[-1]))
                except ValueError: break
            if len(q)>=5: o.append((n,*q[:5]))
    return o
def covers(T,x0,x1,y0,y1):
    """largest side of an uncovered elementary cell of [x0,x1]x[y0,y1]"""
    if not T: return 9.
    A=np.array([t[1:6] for t in T]); assert (A[:,4]>=.5*np.hypot(A[:,2],A[:,3])-1.5e-5).all(),"radius too small"
    snap=lambda v,a,b: (lambda s: s[np.r_[True,np.diff(s)>TOL]])(np.sort(np.clip(np.r_[a,v,b],a,b)))
    X,Y=snap(np.r_[A[:,0],A[:,0]+A[:,2]],x0,x1),snap(np.r_[A[:,1],A[:,1]+A[:,3]],y0,y1); cx,cy=(X[1:]+X[:-1])/2,(Y[1:]+Y[:-1])/2; C=np.zeros((len(cx),len(cy)),bool)
    for a,b,p,q,_ in A: C|=((cx>a)&(cx<a+p))[:,None]&((cy>b)&(cy<b+q))[None]
    bad=~C; return 0. if not bad.any() else max(min(np.diff(X)[i],np.diff(Y)[k]) for i,k in zip(*np.nonzero(bad)))
def show(name,T,box):
    global ok; T=[t for t in T if t[1]<box[1] and t[1]+t[3]>box[0] and t[2]<box[3] and t[2]+t[4]>box[2]]; hole=covers(T,*box); ok&=hole==0
    print("  %-38s %5d tiles, least radius %.4f, region %s: %s"%(name,len(T),min((t[5] for t in T),default=0),np.round(box,5).tolist(),"covered" if hole==0 else "HOLE %.5f"%hole))
def many(name,T,ns,box):
    global ok; by={}
    for t in T: by.setdefault(t[0],[]).append(t)
    miss=[n for n in ns if n not in by]; bad=[n for n in ns if n in by and covers(by[n],*box)>0]; ok&=not miss and not bad
    print("  %-38s %5d tiles, n=%d..%d: missing %s, with holes %s, least radius %.4f"%(name,sum(len(by[n]) for n in ns if n in by),min(ns),max(ns),miss,bad,min((t[5] for t in T),default=0)))
def inputs(d):
    """empty list: the inputs are what the paper says, and all runs used them"""
    e=[]; p=np.load(d+"/pots44.npz"); z=np.load(d+"/sol.npz"); q=p["nodes"]; E=np.r_[1,1.25,1.5,1.75,np.arange(2,44.01,.5)]
    if float(p["om"])!=OMC or float(z["omega"])!=OMC: e.append("omega")
    if len(q)!=len(E) or np.abs(q-E).max()>0 or len(p["p"])!=len(E)-1 or len(p["q"])!=len(E)-1: e.append("list of cells of the potentials")
    if z["nodes"][0]!=1 or z["nodes"][-1]!=60 or len(z["y"])!=len(z["nodes"]) or len(z["b"])!=len(z["nodes"])-1 or np.diff(z["nodes"]).max()>1: e.append("cells of the spiral")
    if os.path.exists(R+"INPUTS_OF_THE_RUNS.txt"):
        h={f:hashlib.sha256(open(d+"/"+f,"rb").read()).hexdigest() for f in ("sol.npz","pots44.npz","borders.npz")}
        e+=["%s: other %s"%(r,f) for a,r,f in (l.split() for l in open(R+"INPUTS_OF_THE_RUNS.txt")) if f in h and a!=h[f]]
    return e
def nearly_real(d):
    """g_1, phi_1 of n=0 (Zernike coefficients, modes -32..32): distance of the function from the multiples of its complex conjugate, for norm 1"""
    z=np.load(d+"/borders.npz"); o=[]
    for k in ("g_a0","phi_a0"): g=z[k]/np.linalg.norm(z[k]); c=np.conj(g[::-1]); o.append(np.linalg.norm(g-np.vdot(c,g)*c))
    return o
def tk2(T):
    """largest t*k0^2, k0=max_j 1/|1+mu-i om j|, over the discs of the core"""
    return max(t*max(1/abs(complex(1+x+w/2,y+h/2-OMC*j)) for j in (-1,0,1))**2 for _,x,y,w,h,t in T)
e0=nearly_real(I); ok&=e0[0]<5e-9 and e0[1]<4e-8; print("border functions of n=0: real up to a factor and %.1e (g_1), %.1e (phi_1); needed 5e-9, 4e-8"%tuple(e0))
b=inputs(I); ok&=not b; print("inputs: omega, list of cells, same files in all runs: %s"%(b or "yes")); S=(-.1,12.,-H,H); keep=None
for prog in ("program1","program2"):
    print(prog); T=read(prog,"C1"); many("C1 n=2..95, whole strip",T,range(2,96),S); T=read(prog,"C3"); many("C3 n=96..139, whole strip",T,range(96,140),S)
    T=read(prog,"C2"); a=[t for t in T if t[0]==0]; c=[t for t in T if t[0]==1]
    show("C2 n=0 right of Omega_0",a,(.25,12.,0.,H)); show("C2 n=0 above Omega_0",a,(-.1,.25,.3,H)); show("C2 n=1 right of Omega_1",c,(.25,12.,-H,H)); show("C2 n=1 above Omega_1",c,(-.1,.25,.3,H)); show("C2 n=1 below Omega_1",c,(-.1,.25,-H,-.35)); keep=c
    T=read(prog,"C4"); show("C4 n=0 Omega_0, with borders",[t for t in T if t[0]==0],(-.1,.25,0.,.3)); show("C4 n=1 Omega_1, with borders",[t for t in T if t[0]==1],(-.1,.25,-.35,.3))
    if prog=="program2": m_=tk2([t for r_ in ("C1","C2","C3","C4") for t in read(prog,r_)]); ok&=m_<=.55; print("  largest t k0^2 of all discs %.3f (needed .55, quadrature)"%m_)
    T=[]; q2=0.                                             # tail: BOX lines of program 1, OK lines of program 2: x, y, w, h, t; q_2 from the RESULT lines
    for f in sorted(glob.glob(R+prog+"/tail/**/*.*",recursive=True)):
        for l in open(f):
            m=re.match(r"(?:BOX|OK) x=(\S+) y=(\S+) w=(\S+) h=(\S+) .*?t=(\S+?):? ",l)
            if m: T.append((0,*[float(v) for v in m.groups()[:4]],float(m.group(5))+6e-5))
            m=re.search(r"RESULT tail.*q2<=([\d.]+).*PASS",l)
            if m: q2=max(q2,float(m.group(1)))
    T=sorted(set(T)); show("T  tail, largest q_2 %.4f"%q2,T,(-.1,12.,-H,H)); ok&=0<q2<=.5
hole=covers(keep[1:],-.1,.25,.3,H) if covers(keep[:1],-.1,.25,.3,H)<9 else 0; hole=max(covers(keep[:i]+keep[i+1:],*r) for i in (0,7,len(keep)-1) for r in ((-.1,.25,.3,H),(.25,12.,-H,H),(-.1,.25,-H,-.35)))
print("control (one tile taken away): %s"%("hole found" if hole>0 else "NOT FOUND")); ok&=hole>0
for name in ("omega+1e-3","one cell left out"):
    with tempfile.TemporaryDirectory() as d:
        for f in ("sol.npz","borders.npz"): shutil.copy(I+"/"+f,d)
        p=dict(np.load(I+"/pots44.npz"))
        if name.startswith("omega"): p["om"]=p["om"]+1e-3
        else: p["nodes"]=np.delete(p["nodes"],20); p["p"]=np.delete(p["p"],20,0); p["q"]=np.delete(p["q"],20,0)
        np.savez(d+"/pots44.npz",**p); r=inputs(d); ok&=len(r)>0; print("control (%s): %s"%(name,"REFUSED: "+"; ".join(r[:2]) if r else "NOT FOUND"))
print("RESULT covercheck: %s"%("PASS" if ok else "FAIL"))
