# Controls that must fail. 1: V/J = .15 at t'/J = .05 (three or four holes stay together); 2: V/J = .45 (no pair); 3: J = 5, t'/J = -.09, V/J = .1 (hole-doped sign).
import os,re,subprocess,sys
from pair_function import pair,S
def geo(p,t3,t4,tag):
    fs=[]
    for n in (1,2,3,4):
        fn=S+"/ctl_%s_%d"%(tag,n);fs.append(fn)
        if n<4 or t4>-50:
            with open(fn,"w") as f: subprocess.run([S+"/labels_a",str(n)],input=" ".join("%.15g"%p[k] for k in ("J","V","t","ut","us"))+"\n",stdout=f,text=True)
        else: open(fn,"w").close()
    with open(S+"/ctl_%s.ph2"%tag,"w") as f:
        for (x,y),v in p["phi"].items(): f.write("%d %d %.15g\n"%(x,y,v))
    return subprocess.run([S+"/make_phi"]+fs+[S+"/ctl_%s.ph2"%tag,str(t3),str(t4)],input="%.15g %.15g %.15g %.15g %.15g %.15g %d %.15g\n"%(p["J"],p["tp"],p["V"],p["ut"],p["us"],p["e"],p["R"],p["t"]),capture_output=True,text=True).stdout.strip().splitlines()[-1]
def e2(J,V,tp):
    r=[]
    for k in ("0","1"):
        o=subprocess.run([S+"/energies","2",str(J),"8000","0","c",str(V)],capture_output=True,text=True,env=dict(os.environ,TP=str(tp),KX=k,KY=k)).stdout;r.append(float(re.search(r"Evar=(\S+)",o)[1]))
    return min(r)
good=0
for name,J,x,v in (("V too small",9.,.05,.15),("V too large",9.,.05,.45),("t' < 0, J = 5",5.,-.09,.10),("inside the region",9.,.05,.30)):
    p=pair(dict(J=J,V=v*J,t=1.,tp=abs(x)*J,us=J,R=5),back=1e-3);eps=e2(J,v*J,x*J)-p["e"];b=p["b1"];need=max(.02,2*eps-b+.02)
    g=geo(p,need,2*eps+.02,"c") if b>0 else "no pair";m=re.search(r"n=4 shapes \d+ MIN=(\S+)",g);proved=b>0 and 2*b-eps>0 and m is not None and float(m[1])>2*eps
    good+=proved==(name=="inside the region")
    print("%-20s J=%g t'/J=%.3f V/J=%.2f: beta1 %.4f eps %.4f, 2 beta1 - eps = %.4f | clusters: %s | %s"%(name,J,x,v,b,eps,2*b-eps,re.sub(r"\|.*","",g).strip(),"proved" if proved else "NOT proved"),flush=True)
print("CONTROLS PASSED" if good==4 else "CONTROLS FAILED")
