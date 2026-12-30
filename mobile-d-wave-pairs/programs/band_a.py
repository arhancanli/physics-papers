# Two holes at fixed total momentum: band width, gap, symmetry (section 6). Lower bounds by comparison functions phi(r) with extra conditions.
# e_s : bound with B >= sig on every state with wrong labels near the holes and B >= se on right-label states with r even;
# A   : min over all r with B(r) < sig of 2 * sum over delta = +-(1,1) of s(r,r+delta) phi(r+delta)/phi(r), s = t' (t' - t^2/us on the four edges of a star);  E2(K0+k) >= e_s + min(sig, A(2-ca-cb)), ca,cb = |cos((kx+-ky)/2)|
# e(c): bound for all momenta K0+k with |cos(kx/2)cos(ky/2)| <= c: at a neighbouring pair with right labels the four t' edges of its stars cost 4(t1+(t'-t1)c), t1 = t^2/us (t1: straight stars)
# nu = e(0): also a bound on the complement of one state (the d-wave combination of neighbouring pairs) at every momentum
import os,sys,math,json,subprocess,numpy as np
from scipy.optimize import linprog
from pair_function import line,cls,DG,S
def tabs(p):
    def r(n,lab):
        env=dict(os.environ)
        if lab: env["LAB"]="1"
        return [l.split() for l in subprocess.run([S+"/labels_a",str(n)],input=line(p),capture_output=True,text=True,env=env,check=True).stdout.splitlines()]
    T1=float(r(1,0)[0][2]);L1=float(r(1,1)[0][2]);N={cls(int(a[2])-int(a[0]),int(a[3])-int(a[1])):float(a[4]) for a in r(2,0)};L={cls(int(a[2])-int(a[0]),int(a[3])-int(a[1])):float(a[4]) for a in r(2,1)}
    WN={};WL={}
    for x in range(0,p["R"]+5):
        for y in range(0,x+1):
            if 0<x+y<=p["R"]+4: v=p["V"]/math.hypot(x,y);WN[(x,y)]=N.get((x,y),2*T1)+v;WL[(x,y)]=min(L.get((x,y),T1+L1),N.get((x,y),2*T1)+2*p["J"])+v
    return T1,WN,WL
def feas(p,WN,WL,e,par,sig,se,cut):
    R=p["R"];tp=p["tp"];C=[c for c in WN if sum(c)%2==par and sum(c)<=R];ix={c:i for i,c in enumerate(C)};m=len(C);A=[];b=[]
    for c in WN:
        if sum(c)%2!=par or sum(c)>R+2: continue
        # nn-pairs: T-table W(1,0) contains the minimum over all labels = right labels
        for right,d0 in ((True,WN[c]-e-(se if par==0 else 0)-(4*p["t"]**2/p["us"]+4*(p["tp"]-p["t"]**2/p["us"])*cut if cut is not None and c==(1,0) else 0)),(False,WL[c]-e-sig)):
            row=np.zeros(m);rhs=0.0
            if c in ix: row[ix[c]]+=d0
            else: rhs-=d0
            for d in DG:
                q=(c[0]+d[0],c[1]+d[1])
                if q==(0,0) or (cut is not None and right and c==(1,0) and abs(q[0])+abs(q[1])==1): continue
                q=cls(*q)
                if q in ix: row[ix[q]]-=2*tp
                else: rhs+=2*tp
            n=abs(row).max() or 1;A.append(-row/n);b.append(-rhs/n)
    r=linprog(np.ones(m)*1e-3,A_ub=np.array(A),b_ub=np.array(b),bounds=[(1e-9,None)]*m,method="highs")
    return {c:r.x[i] for c,i in ix.items()} if r.status==0 else None
def bound(p,sig,se,cut=None):
    # best ut on a grid, then largest e with both parities feasible
    J=p["J"];best=None
    for f in np.arange(1.0,1.56,.05):
        p=dict(p,ut=round(f*J,9));T1,WN,WL=tabs(p);lo,hi=2*J,4*J+p["V"]
        if any(feas(p,WN,WL,lo,q,sig,se,cut) is None for q in (0,1)): continue
        for _ in range(34):
            m=(lo+hi)/2
            if all(feas(p,WN,WL,m,q,sig,se,cut) is not None for q in (1,0)): lo=m
            else: hi=m
        if best is None or lo>best[0]: best=(lo,p,T1,WN,WL)   # pairs at distances beyond R+2 (V/r -> 0) are capped below
    e,p,T1,WN,WL=best;e=min(e,2*T1-8*p["tp"]-(se if cut is None else 0),WL[(p["R"]+4,0)]-p["V"]/(p["R"]+4)-8*p["tp"]-sig)-1e-4*J/9;phi={**feas(p,WN,WL,e,1,sig,se,cut),**feas(p,WN,WL,e,0,sig,se,cut)};g=lambda x,y:phi.get(cls(x,y),1.);A=1e9
    for (x,y) in WN:
        if x+y>p["R"]+2: continue
        k0=2*p["tp"]*sum(g(x+d[0],y+d[1]) for d in DG if (x+d[0],y+d[1])!=(0,0))/g(x,y)
        if WN[(x,y)]-e-k0>=.99*sig: continue                               # B(r) >= .99 sig already (the statement uses .99 sig = .277)
        for X,Y in ((x,y),(y,x),(-x,y),(-y,x)):   # the direction (1,1) seen from all images of r
            s=0
            for d in (1,-1):
                q=(X+d,Y+d)
                if q==(0,0): continue
                star=abs(X)+abs(Y)==1 and abs(q[0])+abs(q[1])==1;s+=2*(p["tp"]-(p["t"]**2/p["us"] if star else 0))*g(*q)/g(X,Y)
            A=min(A,s)
    return e,p["ut"],A
CL=(0.,.4,.7,.85,.9)
if __name__=="__main__":
    from corners import verts
    only=sys.argv[1] if len(sys.argv)>1 else ""
    for n,p in verts():
        if only and only not in n: continue
        u=p["J"]/9;base=json.load(open(os.environ["VDIR"]+"/%s.json"%n))["e"]
        # E2(K0+k) >= e(c) for |cos(kx/2)cos(ky/2)| <= c ; c = 0 is also the bound nu on the second level at every momentum
        print("%s (units J/9) e(c)-e*:"%n+"".join(" c=%.2f %.4f"%(c,(bound(p,0.,0.,c)[0]-base)/u) for c in CL),flush=True)
