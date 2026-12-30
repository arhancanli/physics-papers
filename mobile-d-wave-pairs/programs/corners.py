# Vertex data for the region of the theorem. Units of J at t = 0 (J = infinity): J = 1.  usage: corners.py stage   (0: list, 1: pair functions, 2: T-tables, 3: Phi_3, Phi_4)
import sys,re,json,math,os,subprocess
from pair_function import pair,S
JL=(9,11,14,20,36,"inf")
XL=(.035,.0425,.05)
vlo=lambda x:.30-(4/3)*(x-.035)
vhi=lambda x:.35-(7/3)*(x-.035)
R=5;VD=os.environ.get("VDIR",S+"/v");os.makedirs(VD,exist_ok=True)
def verts():
    for J in JL:
        for i,x in enumerate(XL):
            for s,f in (("lo",vlo),("hi",vhi)):
                j=1. if J=="inf" else float(J);v=round(f(x),12)
                yield "J%s_x%d_%s"%(J,i,s),dict(J=j,V=v*j,t=0. if J=="inf" else 1.,tp=x*j,us=j,R=R)
def pline(p): return " ".join("%.15g"%p[k] for k in ("J","V","t","ut","us"))+"\n"
if __name__=="__main__":
    st=int(sys.argv[1]);only=sys.argv[2] if len(sys.argv)>2 else ""
    for J in JL:
        L=[(n,p) for n,p in verts() if n.startswith("J%s_"%J) and only in n]
        if not L: continue
        if st==1:
            for n,p in L:
                fn=VD+"/%s.json"%n
                if os.path.exists(fn): continue
                q=pair(p,back=1e-3);q["phi"]=[[a,b,v] for (a,b),v in q["phi"].items()];json.dump(q,open(fn,"w"))
                print("%s J=%g V=%.4f tp=%.4f ut=%.5f e*=%.6f beta1=%.5f (times 9/J: %.4f)"%(n,q["J"],q["V"],q["tp"],q["ut"],q["e"],q["b1"],q["b1"]*9/q["J"]),flush=True)
        if st==2:
            Q=[json.load(open(VD+"/%s.json"%n)) for n,p in L]
            for k in (1,2,3,4):
                fn=VD+"/T_J%s_%d.tab"%(J,k)
                if os.path.exists(fn): continue
                with open(fn+".w","w") as f: subprocess.run([S+"/labels_a",str(k)],input="".join(map(pline,Q)),stdout=f,text=True,check=True)
                os.rename(fn+".w",fn)
            print("T-tables J=%s done"%J,flush=True)
        if st==3:
            t3,t4=float(sys.argv[3]),float(sys.argv[4])
            for i,(n,p) in enumerate(L):
                q=json.load(open(VD+"/%s.json"%n));u=q["J"]/9;q["e"]-=1e-4*u;fs=[];ix=[m for m,_ in verts() if m.startswith("J%s_"%J)].index(n)
                for k in (1,2,3,4):
                    fn=VD+"/%s_T%d"%(n,k);fs.append(fn)
                    with open(fn,"w") as f:
                        for l in open(VD+"/T_J%s_%d.tab"%(J,k)):
                            a=l.split();f.write(" ".join(a[:2*k])+" "+a[2*k+ix]+"\n")
                open(VD+"/%s.par"%n,"w").write(" ".join("%.15g"%q[k] for k in ("J","V","t","tp","ut","us","e"))+"\n")
                with open(VD+"/%s.ph2"%n,"w") as f:
                    for a,b,v in q["phi"]: f.write("%d %d %.15g\n"%(a,b,v))
                o=subprocess.run([S+"/make_phi"]+fs+[VD+"/%s.ph2"%n,str(t3*u),str(t4*u),VD+"/%s.ph34"%n],input="%.15g %.15g %.15g %.15g %.15g %.15g %d %.15g\n"%(q["J"],q["tp"],q["V"],q["ut"],q["us"],q["e"],q["R"],q["t"]),capture_output=True,text=True).stdout
                print(n,"(units J/9: %.4g)"%u,"|".join(re.sub(r"\|.*MB","MB",l) for l in o.splitlines()[2:]),flush=True)
