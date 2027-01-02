"""Upper bound of the energy at the triangle (Section 2 of the paper): the trial function in records/triangle.txt, evaluated by program A (balls) and program B (intervals).   usage: triangle.py FUNCTION.txt THREADS   env SC"""
import os, sys, subprocess, re
SC=os.environ["SC"]; th=sys.argv[2]; l=open(sys.argv[1]).read().split("\n"); h=l[4].split(); assert l[0]=="2 3" and [float(x) for q in l[1:4] for x in q.split()]==[0,0,1.65,0,.825,1.428955078125]
run=lambda *c:subprocess.run(c,capture_output=True,text=True).stdout.strip().split("\n")[-1]
f=SC+"/tri_a.txt"; open(f,"w").write("\n".join(l[:4])+"\n-3.0 0.001 %s %s\n"%(h[5],h[6])+"\n".join(l[5:])); a=run(SC+"/a_form2",f,"E",th); b=run(SC+"/b_form2","E",sys.argv[1],th); os.remove(f)
ua=float(re.fullmatch(r"RESULT E upper (\S+) radius \S+",a)[1])+1e-12; ub=float(re.fullmatch(r"RESULT energy quotient in \[(\S+),(\S+)\]",b)[2])+1e-10
print("functions",h[5]); print("program A: E <= %.12f"%ua); print("program B: E <= %.12f"%ub); ok=ua<=-1.343606 and ub<=-1.343606; print("RESULT triangle: E <= -1.343606","OK" if ok else "NOT"); sys.exit(0 if ok else 1)
