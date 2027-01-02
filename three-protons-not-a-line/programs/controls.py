"""False statements and damaged records that must be refused, by each program separately.   usage: controls.py PYTHON OUTFOLDER   env SC; OUTFOLDER contains function_88_100.txt from node.py"""
import sys, os, json, copy, subprocess, re
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); PY,OUT=sys.argv[1:3]; SC=os.environ["SC"]; import cover_1, cover_2, b_levels, seal
rec={x:{(r["ia"],r["ib"]):r for r in map(json.loads,open(H+"/records/%s.jsonl"%x)) if r["ok"]} for x in "AB"}; T=OUT+"/damaged.jsonl"; n=wrong=0
def say(what,refused):
    global n,wrong
    n+=1; wrong+=not refused; print("as it must be" if refused else "WRONG",what,flush=True)
def lines(r,which):
    """(program 1, program 2) accept the record?"""
    one=(cover_1.level_a if which=="A" else cover_1.level_b)(r) is not None; open(T,"w").write(json.dumps(r)+"\n"); return one,len(cover_2.levels([T])[0])==1
def matrix(r,which,pos,new):
    if which=="A": w=r["Q"].split(); i=w.index("Q")+1+2*pos; w[i],w[i+1]=map(repr,new(float(w[i]),float(w[i+1]))); r["Q"]=" ".join(w)
    else: w=r["form"][1].split(); i=1+2*pos; m,d=new((float(w[i])+float(w[i+1]))/2,(float(w[i+1])-float(w[i]))/2); w[i],w[i+1]=repr(m-d),repr(m+d); r["form"][1]=" ".join(w)
def damages(r,which):
    # after each of these changes a new, fitting seal is computed, so that the contents are tested
    yield "failed attempt (ok false)",lambda r:r.update(ok=False)
    yield "record of another node",lambda r:r.update(ia=r["ia"]+1)
    if which=="B":
        yield "no lines with the distances of the levels",lambda r:r.pop("counts")
        yield "a level line of another node",lambda r:r["counts"].__setitem__(0,r["counts"][0].replace(" b "," b 1"))
    yield "level z raised by .01 without a proof",lambda r:r.update(z=r["z"]+.01)
    if r["kind"]=="N0" and which=="A": yield "one-electron level not proved",lambda r:r.update(s=r["s"].replace("OK","NO"))
    if r["kind"]=="N0" and which=="B": yield "one-electron level and z raised together",lambda r:r.update(z=r["z"]+.01,nu=r["nu"]+.005)
    if r["kind"]=="N0": return
    N=int(r["kind"][1:]); last=N*(N+1)//2-1
    yield "sign of a diagonal element",lambda r:matrix(r,which,last,lambda m,d:(-m,d))
    yield "radius larger than the element",lambda r:matrix(r,which,0,lambda m,d:(m,2*abs(m)))
    yield "one-electron level missing",lambda r:(r["S"] if which=="A" else r["levels"]).pop(-2)
    yield "one-electron level not proved",(lambda r:r["S"].__setitem__(0,r["S"][0].replace("OK","NO"))) if which=="A" else (lambda r:r["levels"][0].__setitem__(3,False))
    yield "lowest one-electron level lower by 1",(lambda r:r["S"].__setitem__(0,re.sub(r"nu (\S+)",lambda m:"nu %r"%(float(m[1])-1),r["S"][0]))) if which=="A" else (lambda r:r["levels"][0].__setitem__(2,r["levels"][0][2]-1))
    yield "other part of the kinetic energy",(lambda r:r["S"].__setitem__(0,r["S"][0].replace("eps0 0.001","eps0 0.002"))) if which=="A" else (lambda r:r.update(eps0=.002))
def main():
    for which in "AB":
        for node in ((16,53),(88,100),(64,88),(240,590)):
            r=rec[which][node]; name="record %s, a=%g b=%g %s"%(which,node[0]/64,node[1]/64,r["kind"]); say(name+", unchanged: accepted by both",lines(r,which)==(True,True))
            for what,f in damages(r,which): q=copy.deepcopy(r); f(q); seal.add(q); x=lines(q,which); say(name+", %s: refused by both"%what,x==(False,False))
    # the level raised in the record and in the line of the form, the matrix unchanged: only the seal shows it
    for which in "AB":
        r=copy.deepcopy(rec[which][88,100]); z=r["z"]; r["z"]=z+.01; old,new="z %.17g "%z,"z %.17g "%(z+.01)
        if which=="A": assert old in r["Q"]; r["Q"]=r["Q"].replace(old,new)
        else: assert old in r["form"][0]; r["form"][0]=r["form"][0].replace(old,new)
        say("record %s, a=1.375 b=1.5625, z raised by .01 in the record and in the form, old seal: refused by both"%which,lines(r,which)==(False,False)); print("  (known limit: with a new seal the answers are %s; then only a new run of the form can refuse it)"%(lines(seal.add(r),which),))
    r=copy.deepcopy(rec["B"][16,53]); r["ib"]=54; say("one-electron record B moved to another node, old seal: refused by both",lines(r,"B")==(False,False))
    # the covering itself
    L=json.load(open(H+"/records/cover.json")); k=next(i for i,r in enumerate(L["rects"]) if L["nodes"][r[4]][:2]==[88,100]); A=[json.loads(l) for l in open(H+"/records/A.jsonl")]
    def cover(what,L2,R2):
        open(OUT+"/damaged_list.json","w").write(json.dumps(L2)); open(T,"w").write("".join(json.dumps(r)+"\n" for r in R2))
        x=[subprocess.run([PY,"-B",H+"/%s.py"%p,OUT+"/damaged_list.json",T],capture_output=True,text=True) for p in ("cover_1","cover_2")]; say("covering, %s: refused by both"%what,all(y.returncode==1 and "NOT COMPLETE" in y.stdout.strip().split("\n")[-1] for y in x))
    cover("node a=1.375 b=1.5625 without a record",L,[r for r in A if (r["ia"],r["ib"])!=(88,100)])
    def ed(i,j,v): M=copy.deepcopy(L); M["rects"][i][j]=v; return M
    M=copy.deepcopy(L); M["rects"]=[r for r in M["rects"] if not (r[0]<=1.40625<=r[1] and r[2]<=1.53125<=r[3])]; cover("the rectangle at a=1.40625 b=1.53125 missing",M,A)
    M=copy.deepcopy(L); M["rects"]=[r for r in M["rects"] if r[3]<=19]; cover("without the rectangles of the strip 19<=b<=20",M,A)
    cover("wrong scale t in one rectangle",ed(k,6,L["rects"][k][6]*1.2),A); cover("one rectangle ten times as wide",ed(k,1,L["rects"][k][1]+9*(L["rects"][k][1]-L["rects"][k][0])),A)
    # the integrals: a level above the energy; the count of pairs stays the same, so the form must not be negative
    f=open(OUT+"/function_88_100.txt").read().split("\n"); w=f[4].split(); z0=float(w[0]); z=-1.2700; w[0]=repr(z); open(OUT+"/false_b.txt","w").write("\n".join(f[:4]+[" ".join(w)]+f[5:]))
    r=rec["B"][88,100]; U=1/1.375+1/1.5625+1/2.9375; al=[x[2] for x in r["levels"][:-1]]; pairs=lambda z:sum(al[i]+al[j]<z-U for i in range(len(al)) for j in range(i,len(al))); assert pairs(z)==pairs(z0)==int(w[-1]) and al[0]+al[-1]>z-U and 2*r["levels"][-1][2]>z-U
    o=subprocess.run([SC+"/b_form1","C",OUT+"/false_b.txt","2"],capture_output=True,text=True).stdout.strip().split("\n")[-1]; say("form of program B at the level -1.2700, above the energy (<=-1.2746) at a=1.375 b=1.5625: not negative","NOT NEGATIVE" in o)
    open(OUT+"/false_a.txt","w").write("\n".join(f[:4])+"\n%r %s %s %s\n"%(z,w[1],w[5],w[6])+"\n".join(f[5:])); o=subprocess.run([SC+"/a_form1",OUT+"/false_a.txt","Q","2"],capture_output=True,text=True).stdout.strip().split("\n")[-1]; say("form of program A at the same level: not negative","Q NOT directions" in o)
    # one-electron levels: .003 higher than certified
    for a,b,e,nu,m,j,M in ((5.,20.15625,0.,-.7872468+.003,0,0,16),(1.375,1.5625,1e-3,r["levels"][0][2]+.003,0,0,12),(1.375,1.5625,1e-3,r["levels"][1][2]+.003,0,1,12)):
        o=subprocess.run([SC+"/a_levels"],input="%r %r %r %r %d %d %d\n"%(a,b,e,nu,m,j,M),capture_output=True,text=True).stdout; say("one-electron level %.7f, .003 too high, a=%g b=%g: refused by both"%(nu,a,b),o.startswith("NO") and not b_levels.certify(a,b,e,M,m,j,nu)[0])
    for p in ("far_1","far_2"): o=subprocess.run([PY,"-B",H+"/%s.py"%p,"-1.2"],capture_output=True,text=True); say(p+" with a much lower energy -1.2 for the hydrogen molecule: refused",o.returncode==1 and o.stdout.strip().endswith("NOT"))
    print("RESULT controls:","OK" if not wrong else "NOT","%d of %d as they must be"%(n-wrong,n)); sys.exit(1 if wrong else 0)
if __name__=="__main__": main()
