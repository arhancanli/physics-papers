"""Search of the trial function for the triangle (0,0),(1.65,0),(.825,1.428955078125) in floating point; writes records/triangle.txt (exponents, centres, coefficient of every function).  Not needed for the proof.   env SC   usage: triangle_search.py OUT.txt"""
import sys, os, subprocess, numpy as np, math, time
SC=os.environ["SC"]; K=np.array([[0.,0.],[1.65,0.],[.825,1.428955078125]]); rng=np.random.default_rng(7); t0=time.time(); g=[]
one=[(k,x) for k in K for x in (.2,.55,1.5,4.5,15.,55.,220.,1000.)]+[((K[i]+K[j])/2,x) for i in range(3) for j in range(i) for x in (.3,.9,2.5)]+[(K.mean(0),.25),(K.mean(0),.8)]; sm=[o for o in one if o[1]<5]
for i,(s,x) in enumerate(sm):
    for t,y in sm[i:]: g.append((x,0.,y,*s,*t))
for s,x in one:
    if x>5:
        for t,y in sm:
            if y<3: g.append((x,0.,y,*s,*t))
for _ in range(550):
    s=[];x=[]
    for e in range(2):
        u=rng.random(); s.append(K[rng.integers(3)] if u<.6 else rng.dirichlet([.8]*3)@K); x.append(math.exp(rng.uniform(math.log(.15),math.log(12. if u<.6 else 3.))))
    q=math.exp(rng.uniform(math.log(.04),math.log(8.))); g.append((x[0]+q,-q,x[1]+q,*s[0],*s[1]))
g=np.array(g); n=len(g)
def write(fn,co):
    with open(fn,"w") as f: f.write("2 3\n"+"\n".join("%r %r"%tuple(map(float,k)) for k in K)+"\n-1.3 0.001 0.2 16 16 %d %d\n"%(n,0 if co is None else 1)+"\n".join(" ".join(repr(float(y)) for y in ([*h] if co is None else [*h,co[i]])) for i,h in enumerate(g))+"\n")
write(SC+"/t2.f",None); subprocess.run([SC+"/b_form2","F",SC+"/t2.f",SC+"/t2.o","2"],check=True); X=np.fromfile(SC+"/t2.o").reshape(5,n,n); d=1/np.sqrt(np.diag(X[0])); O=X[0]*d*d[:,None]; A=X[4]*d*d[:,None]; w,v=np.linalg.eigh(O); k=w>1e-10; Y=v[:,k]/np.sqrt(w[k]); e,c=np.linalg.eigh(Y.T@A@Y); U=sum(1/np.linalg.norm(K[i]-K[j]) for i in range(3) for j in range(i))
print("functions",n,"floating energy %.8f"%(e[0]+U),"%.0fs"%(time.time()-t0),flush=True); write(sys.argv[1],Y@c[:,0]*d)
for x in ("f","o"): os.remove(SC+"/t2."+x)
print("RESULT triangle function written")
