"""Certificates of the nodes from the beginning: for every node of the list one search of trial functions (b_node.py), then BOTH programs on the same functions and the same proposed one-electron levels.
usage: node.py LIST.json THREADS OUTFOLDER [all | ia,ib;ia,ib | K/N] [FUNCTIONFOLDER]     env SC = folder with the compiled programs
K/N: the K-th of N groups of nodes.  Writes OUTFOLDER/A.jsonl, B.jsonl (format of records/) and the trial functions function_ia_ib.txt with the levels in the last line; nodes already certified there are skipped.
With FUNCTIONFOLDER nothing is searched: functions and levels are read from the files function_ia_ib.txt of this folder, and both programs compute the matrix and the levels again."""
import sys, os, json, time, subprocess, math, shutil
os.environ["KEEP"]="1"; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); import b_node as N, seal
SC=os.environ["SC"]; L=[tuple(x) for x in json.load(open(sys.argv[1]))["nodes"]]; th=sys.argv[2]; OUT=sys.argv[3]; FA,FB=[os.path.join(OUT,x+".jsonl") for x in "AB"]; FF=sys.argv[5] if len(sys.argv)>5 else None
name=lambda ia,ib:"function_%d_%d.txt"%(ia,ib)
def have(fn):
    d={}
    if os.path.exists(fn):
        for r in map(json.loads,open(fn)):
            if r["ok"]: k=(r["ia"],r["ib"]); d[k]=max(r["z"],d.get(k,-99.))
    return d
def program_a(r):
    ia,ib=r["ia"],r["ib"]; a,b=ia/64,ib/64; U=1/a+1/b+1/(a+b); q=dict(ia=ia,ib=ib,U=U); t=time.time()
    if r["kind"]=="N0":
        nu=r["nu"]; s=subprocess.run([SC+"/a_levels"],input="%r %r 0.0 %r 0 0 %d\n"%(a,b,nu,r["M"]),capture_output=True,text=True).stdout.split("\n"); q.update(kind="N0",s=s[0],ok=s[0].startswith("OK"),el=2*nu,z=2*nu+U); return q
    c=os.path.join(OUT,name(ia,ib)); l=open(c).read().split("\n"); z,e0,_,_,_,n,nd=l[4].split(); fn="%s/q%d_%d.a"%(SC,ia,ib); open(fn,"w").write("\n".join(l[:4])+"\n%s %s %s %s\n"%(z,e0,n,nd)+"\n".join(l[5:])); o=subprocess.run([SC+"/a_form1",fn,"Q",th],capture_output=True,text=True).stdout.strip().split("\n"); os.remove(fn)
    s=subprocess.run([SC+"/a_levels"],input="".join("%r %r %s %r %d %d 12\n"%(a,b,e0,nu,m,j) for m,j,nu,_ in r["levels"]),capture_output=True,text=True).stdout.strip().split("\n")
    q.update(kind="N"+nd,z=float(z),el=float(z)-U,al=[x[2] for x in r["levels"][:-1]],be=r["levels"][-1][2],Q=o[0],S=s[:-1],ok=o[-1].startswith("RESULT Q NEGATIVE directions "+nd) and s[-1].startswith("RESULT ALL OK"),sec=round(time.time()-t,1)); return q
def stored(ia,ib,z0):
    """program B with the functions and the proposed levels of a file"""
    t=time.time(); f=os.path.join(FF,name(ia,ib)); g=os.path.join(OUT,name(ia,ib)); a,b=ia/64,ib/64; r=dict(ia=ia,ib=ib,flag=1,planned=z0,ok=False)
    if not os.path.exists(f): r.update(z=None,why="no file "+name(ia,ib)); return r
    shutil.copy(f,g); l=open(g).read().split("\n"); z,e0,_,_,_,n,nd=l[4].split(); n,nd=int(n),int(nd); assert l[0]=="1 3" and [float(x) for x in l[1:4]]==[-a,0.,b] and l[5+n].startswith("levels ")
    w=l[5+n].split()[1:]; lev=[(int(w[i]),int(w[i+1]),float(w[i+2])) for i in range(0,len(w),3)]; o=subprocess.run([SC+"/b_form1","C",g,th],capture_output=True,text=True).stdout.strip().split("\n")
    r.update(z=float(z),kind="N%d"%nd,J=len(lev)-2,levels=[[m,j,nu,bool(N.certify(a,b,float(e0),12,m,j,nu)[0])] for m,j,nu in lev],eps0=float(e0),nc=n,form=o[-3:-1],res=o[-1]); r["ok"]=all(x[3] for x in r["levels"]) and o[-1]=="RESULT form NEGATIVE nd %d z %.10f"%(nd,float(z)); r["sec"]=round(time.time()-t,1); return r
def one(ia,ib,fl,z):
    """records of both programs for one node; a second and a third search if one of the programs refuses the first functions"""
    for seed,nc in ((11,170),(12,330),(13,330)) if fl and not FF else ((11,170),):
        r=stored(ia,ib,z) if fl and FF else N.node(ia,ib,min(fl,1),z,int(th),seed=seed,nc=nc)
        if fl and not FF and r["ok"]:                                              # the trial functions, input of b_form C, and the levels
            with open("%s/q%d_%d.c"%(SC,ia,ib),"a") as f: f.write("levels "+" ".join("%d %d %r"%(m,j,nu) for m,j,nu,_ in r["levels"])+"\n")
            os.replace("%s/q%d_%d.c"%(SC,ia,ib),os.path.join(OUT,name(ia,ib)))
        q=program_a(r) if r["ok"] else dict(ia=ia,ib=ib,ok=False,z=None,kind="none")
        if r["ok"]: r["counts"]=seal.count_lines(r); r["ok"]=seal.bound(r)
        open(FB,"a").write(json.dumps(seal.add(r))+"\n"); open(FA,"a").write(json.dumps(seal.add(q))+"\n")
        if r["ok"] and q["ok"] and r["z"]>=z-1e-9: return r,q,True
    return r,q,False
sel=sys.argv[4] if len(sys.argv)>4 else "all"; L.sort(key=lambda x:(x[2]>0,x[1],x[0])); bad=0
if "/" in sel: k,n=map(int,sel.split("/")); assert 1<=k<=n; L=L[k-1::n]
elif sel!="all": w={tuple(map(int,x.split(","))) for x in sel.split(";")}; L=[x for x in L if (x[0],x[1]) in w]; assert len(L)==len(w)
for ia,ib,fl,z in L:
    if have(FB).get((ia,ib),-99)>=z-1e-9 and have(FA).get((ia,ib),-99)>=z-1e-9: continue
    t=time.time(); r,q,good=one(ia,ib,fl,z); bad+=not good
    X=[float(x) for x in q["Q"].split(" Q ")[1].split(" N11")[0].split()[::2]] if "Q" in q else []; Y=[float(x) for x in r["form"][1].split()[1:-2:2]] if q.get("Q") else []
    print("node a %.7g b %.7g"%(ia/64,ib/64),"needed",z,"certified",r.get("z"),r.get("kind"),"variational",round(r["up"],5) if r.get("up") else "-","form",r.get("w"),"functions",r.get("nc"),"largest difference of the two forms %.1e"%max([abs(x-y) for x,y in zip(X,Y)],default=0),"GOOD" if good else "FAILED B %s A %s %s"%(r["ok"],q["ok"],r.get("why")),"%.0fs"%(time.time()-t),flush=True)
print("RESULT node: nodes %d, failed %d"%(len(L),bad),"OK" if not bad else "NOT"); sys.exit(1 if bad else 0)
