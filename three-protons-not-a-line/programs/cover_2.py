"""Covering (Section 6 of the paper), program 2: ball arithmetic of python-flint.  The number v of the one-node lemma is evaluated with X0 = whole rectangle as a ball, without any monotonicity; rectangles are cut into pieces until it is decided.
usage: cover_2.py LIST.json planned | cover_2.py LIST.json RECORDS.jsonl...     levels: records of program A are examined by check() of read_a.py, records of program B here."""
import json, sys, os, numpy as np
from flint import arb, ctx, fmpq
ctx.prec=80
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); from read_a import check, Uf; from seal import sealed, bound
R0=arb(fmpq(13433,10000)); S=R0.sqrt()
def ball(l,h): l,h=arb(l),arb(h); return (l+h)/2+arb(0,1)*((h-l)/2)
def top(x): return arb(x.upper())
def mx(x,y): return x if x>=y else y
CI=[arb(fmpq(29,5)),arb(fmpq(12,5)),arb(fmpq(17,10)),arb(fmpq(3,2))]            # -w'' on the four quarters of the ramp; w(1)=1, w'(1)=0
def pieces(n):
    out=[]; w,s=arb(1),arb(0)
    for i in (3,2,1,0):
        for q in range(n): x=(arb(q)+arb(0.5)+arb(0,0.5))/(4*n); out.append((CI[i],w-s*x-CI[i]*x*x/2,s+CI[i]*x))
        w,s=w-s/4-CI[i]/32,s+CI[i]/4
    assert abs(w)<1e-15; return out,s
PC,SLOPE=pieces(240); MM=1-sum((w for _,w,_ in PC),arb(0))/(4*240)                 # mean of the enclosures of w
MM=arb(MM.upper())
NE=140; G={}
for sg in (1,-1):
    m=arb(0); G[sg]=[]
    for k in range(NE):
        e=(arb(k)+arb(0.5)+arb(0,0.5))/200
        for c,w,s in PC:
            y=1+sg*e*w; val=top(c/4*e*abs(y**-3-1)-arb(5)/8*(e*s)**2*y**-4); m=mx(m,val)
        G[sg].append(m)
G[-1]=[mx(x,y) for x,y in zip(G[1],G[-1])]
def kin(e,p): return e*e*(3+2*e)/(1+e)**2 if p else e*e*(3-2*e)/(1-e)**2
def v_of(a0,a9,b0,b9,Y1,Y2,a1,b1,t,f,g):
    A,B=ball(a0,a9),ball(b0,b9); x,y=Y1/A-1,Y2/B-1; al,be,ga=top(abs(x)),top(abs(y)),top(abs((Y1+Y2)/(A+B)-1)); pa,pb=bool(x>=0),bool(y>=0)
    sa,sb=top(al/(1-MM*f)),top(be/(1-MM*g)); s1=mx(sa,sb)
    if not s1<0.69: return arb(1)
    ha,hb=1/(f*A),1/(g*B); s2=SLOPE*mx(top(sa*ha),top(sb*hb)); U=1/A+1/B+1/(A+B); gk=lambda e,p:G[1 if p else -1][int(float(e*200))]
    LT=mx(top(kin(sa,pa)),top(kin(sb,pb)))*R0+2*mx(top(gk(sa,pa)*ha**2),top(gk(sb,pb)*hb**2))
    return -R0*t*(2-t)+abs(t*(t-1))*(2*s1*R0+s2*S)+t*t*LT+t*s1**2/(1-s1)**3*(S+(S+2*R0+U)/24)+t*(al**2/Y1+be**2/Y2+ga**2/(Y1+Y2))
def excluded(r,a1,b1,t,f,g,e,depth=0):
    v=v_of(*r,a1*t,b1*t,a1,b1,t,f,g)
    if v<e and v<=0: return True,float((e-v).lower())
    if depth>=13: return False,0.
    a0,a9,b0,b9=r; m,n=(a0+a9)/2,(b0+b9)/2; w=9.
    for q in ((a0,m,b0,b9),(m,a9,b0,b9)) if a9/a0>b9/b0 else ((a0,a9,b0,n),(a0,a9,n,b9)):
        ok,x=excluded(q,a1,b1,t,f,g,e,depth+1); w=min(w,x)
        if not ok: return False,0.
    return True,w
def levels(files):
    out={}; bad=0
    for fn in files:
        for l in open(fn):
            r=json.loads(l); U=Uf(arb(fmpq(r["ia"],64)),arb(fmpq(r["ib"],64))); z=None
            if "S" in r or "s" in r: z=check(r); z=None if z is None else z+U
            elif r.get("ok") and sealed(r) and bound(r):
                lam=arb(r["z"])-U
                if r["kind"]=="N0": z=arb(r["z"]) if 2*arb(r["nu"])>=lam else None
                else:
                    P={(m,j):arb(nu) for m,j,nu,k in r["levels"] if k}; J=max(j for m,j in P if m==0); N=int(r["kind"][1:]); w=[arb(float(x)) for x in r["form"][1].split()[1:]]; X={}; k=0; h=r["form"][0].split(); head=h[1:4]==["%.17g"%(-r["ia"]/64),"0","%.17g"%(r["ib"]/64)] and float(h[h.index("z")+1])==r["z"] and float(h[h.index("eps0")+1])==r["eps0"] and int(h[h.index("nd")+1])==N
                    for p in range(N):
                        for q in range(p+1): X[p,q]=-ball(w[2*k]-abs(w[2*k])*1e-11,w[2*k+1]+abs(w[2*k+1])*1e-11); k+=1
                    ok=head and len([1 for m,j in P if m==0])==J+1 and 2*P[1,0]>=lam and P[0,0]+P[0,J]>=lam and P[0,J]<0 and sum(1 for i in range(J) for q in range(i,J) if not P[0,i]+P[0,q]>=lam)<=N and all(P[0,i]<=P[0,i+1] for i in range(J))
                    for p in range(N): ok=ok and X[p,p]>sum((abs(X[max(p,q),min(p,q)]) for q in range(N) if q!=p),arb(0))      # diagonal dominance: the trial functions diagonalise the form
                    z=arb(r["z"]) if ok else None
            if z is None: bad+=1; continue
            k=(r["ia"],r["ib"]); z=arb(z.lower()); out[k]=z if k not in out or z>out[k] else out[k]
    return out,bad
def main():
    L=json.load(open(sys.argv[1])); nodes=L["nodes"]; bad=0
    if sys.argv[2]=="planned": lev={(x[0],x[1]):arb(x[3]) for x in nodes}
    else: lev,bad=levels(sys.argv[2:])
    fail=0; worst=9.
    for r in L["rects"]:
        n=nodes[r[4]]; e=lev.get((n[0],n[1]))
        if e is None: fail+=1; continue
        a1,b1=arb(fmpq(n[0],64)),arb(fmpq(n[1],64)); a1,b1=(b1,a1) if r[5] else (a1,b1); ok,w=excluded(tuple(r[:4]),a1,b1,arb(r[6]),arb(fmpq(round(r[7]*100),100)),arb(fmpq(round(r[8]*100),100)),e); fail+=not ok; (print('fails',r[:4],n,float(e),float(v_of(*r[:4],a1*arb(r[6]),b1*arb(r[6]),a1,b1,arb(r[6]),arb(fmpq(round(r[7]*100),100)),arb(fmpq(round(r[8]*100),100)))),r[6:]) if not ok and sys.argv[2]=='planned' else 0); worst=min(worst,w)
    xs=np.unique(np.concatenate([np.array([r[:4] for r in L["rects"]]).ravel(),[.125,11.,19.,20.]])); G=np.zeros((len(xs)-1,)*2,bool); q=lambda x:int(np.searchsorted(xs,x))
    for r in L["rects"]: G[q(r[0]):q(r[1]),q(r[2]):q(r[3])]=True
    top_=lambda x:20. if x>=11 else 19.; hole=sum(int((~G[i,i:q(top_(xs[i]))]).sum()) for i in range(len(G)) if xs[i]<top_(xs[i])); full=xs[0]<=.125 and xs[-1]>=20
    print("rectangles",len(L["rects"]),"failing",fail,"uncovered cells",hole,"region reached",bool(full),"lines refused",bad,"smallest surplus of a piece %.2e"%worst)
    print("RESULT cover:","COMPLETE%s"%(" (planned levels only)" if sys.argv[2]=="planned" else "") if not fail and not hole and full else "NOT COMPLETE"); sys.exit(0 if not fail and not hole and full else 1)
if __name__=="__main__": main()
