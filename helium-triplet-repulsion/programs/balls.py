# PROGRAM A: ball arithmetic (python-flint, 512 bits). Bounds for <1/r12> and for the levels, for every state in vectors.json, and all steps between the points.
# H(mu) = -(D1+D2)/2 - 1/r1 - 1/r2 + mu/r12, mu = 1/Z, S states, variables r1, r2, r12; volume element r1 r2 r12 dr1 dr2 dr12 (factor 8 pi^2 dropped).
# usage: balls.py vectors.json OUT.json [control]      controls: rho symmetry integral swap gap
import resource, sys, json, time
from math import comb
from fractions import Fraction as Fr
import flint
from flint import arb, acb, fmpq, arb_mat
flint.ctx.prec = 512
CTRL=sys.argv[3] if len(sys.argv)>3 else ""
class Refused(Exception): pass
def peak():
    p = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=="darwin" else 2**10)
    if p > 280: print("STOP: peak MB", p); sys.exit(3)
    return p
F=[1]
for _n in range(1,400): F.append(F[-1]*_n)
class Tab:
    """K(a,b,c) = int over the triangle region r1^a r2^b r12^c e^{-A r1 - B r2}; a,b,c >= -1, not (a = b = -1)."""
    def __init__(s,A,B,M=60):
        s.A=arb(A); s.B=arb(B); s.eq=(A==B); s.M=M; s.g={}; s.k={}
        s.Lt={}; s.log1=(1+s.B/s.A).log(); s.log2=(1+s.A/s.B).log()
        A,B=s.A,s.B
        L=[]
        if s.eq:
            for a in range(1,M+2):
                t=2*F[a-1]/A**a
                if a>=2: t+=a*(a-1)*L[a-2]
                L.append(t/(2*a*A))
        else:
            d=A*A-B*B; L.append(2*(A/B).log()/d)
            for a in range(1,M+1):
                t=2*a*A*L[a-1]-2*F[a-1]/A**a
                if a>=2: t-=a*(a-1)*L[a-2]
                L.append(t/d)
        s.rows=[L]
        s.m1=s.dil(A,B); s.m2=s.dil(B,A)
    def dil(s,A,B):
        z=B/A
        if s.eq: return arb.pi()**2/4/B
        def G(z): return -z.log()*((1+z)/(1-z)).log()/2+(acb(z).polylog(2).real-acb(-z).polylog(2).real)/2
        v=G(z) if z<1 else arb.pi()**2/4-G(1/z)
        return 2*v/B
    def L(s,a,b):
        if a==-1:
            q=s.Lt.get((a,b))
            if q is None:
                q=s.m1 if b==0 else (b*s.L(-1,b-1)-s.A*s.L(0,b-1))/s.B
                s.Lt[a,b]=q
            return q
        if b==-1:
            q=s.Lt.get((a,b))
            if q is None:
                q=s.m2 if a==0 else (a*s.L(a-1,-1)-s.B*s.L(a-1,0))/s.A
                s.Lt[a,b]=q
            return q
        while len(s.rows)<=b:
            n=len(s.rows)-1; R=s.rows[-1]
            s.rows.append([((i+n+2)*R[i]-s.A*R[i+1])/s.B for i in range(len(R)-1)])
        return s.rows[b][a]
    def Rg(s,p,q,sw):   # r1>r2 (sw=0); sw=1: roles exchanged
        key=(p,q,sw); v=s.g.get(key)
        if v is None:
            A,B=(s.B,s.A) if sw else (s.A,s.B)
            if p==-1:
                x=B/(A+B); v=(s.log2 if sw else s.log1)
                for m in range(1,q+1): v-=x**m/m
                v=v*F[q]/B**(q+1)
            else:
                v=arb(0)
                for m in range(p+1): v+=arb(F[p]//F[m]*F[m+q])/(A**(p-m+1)*(A+B)**(m+q+1))
            s.g[key]=v
        return v
    def K(s,a,b,c):
        v=s.k.get((a,b,c))
        if v is None:
            if c==-1: v=s.L(a,b)
            else:
                v=arb(0)
                for j in range(1,c+2,2):
                    v+=comb(c+1,j)*(s.Rg(a+c+1-j,b+j,0)+s.Rg(b+c+1-j,a+j,1))
                v=2*v/(c+1)
            if CTRL=="integral" and (a,b,c)==(1,1,1): v=v*fmpq(1001,1000)
            s.k[a,b,c]=v
        return v
def Hmono(i,j,k,al,be,mu):
    """H (r1^i r2^j r12^k e^{-al r1 - be r2}) as dict of monomials"""
    d={}
    def add(p,q,r,c):
        if c!=0: d[p,q,r]=d.get((p,q,r),0)+c
    h=fmpq(-1,2)
    add(i-2,j,k,h*i*(i+1)); add(i-1,j,k,-2*h*al*(i+1)-1); add(i,j,k,h*(al*al+be*be))
    add(i,j-2,k,h*j*(j+1)); add(i,j-1,k,-2*h*be*(j+1)-1)
    add(i,j,k-2,2*h*k*(k+1)); add(i,j,k-1,mu)
    if k:
        for (c,p) in ((h*k*i,2),(-h*k*al,1)):
            add(i-p+2,j,k-2,c); add(i-p,j+2,k-2,-c); add(i-p,j,k,c)
        for (c,p) in ((h*k*j,2),(-h*k*be,1)):
            add(i,j-p+2,k-2,c); add(i+2,j-p,k-2,-c); add(i,j-p,k,c)
    return {m:c for m,c in d.items() if c!=0}
class Tabs:
    def __init__(s): s.t={}
    def get(s,A,B):
        k=(str(A),str(B))
        if k not in s.t: s.t[k]=Tab(A,B)
        return s.t[k]
def inner(f,g,sg,tabs,dc=0):
    """f, g: lists of (alpha,beta,{(i,j,k):c}); functions f(1,2)+sg f(2,1). Value of <f, r12^dc g>/2"""
    tot=arb(0)
    for (a,b,P) in f:
        for (a2,b2,Q) in g:
            T=tabs.get(a+a2,b+b2); X=tabs.get(a+b2,b+a2)
            for (i,j,k),c in P.items():
                s=arb(0)
                for (l,m,n),e in Q.items():
                    s+=e*(T.K(i+l+1,j+m+1,k+n+1+dc)+sg*X.K(i+m+1,j+l+1,k+n+1+dc))
                tot+=c*s
    return tot
def R(n): return {p:fmpq((-1)**p*comb(n,n-1-p)*2**p,n**p*F[p]) for p in range(n)}
def unk(n,m):  # ns ms
    P,Q=R(n),R(m); return [(fmpq(1,n),fmpq(1,m),{(i,j,0):a*b for i,a in P.items() for j,b in Q.items()})]
def setu(sg,N,extra):
    u=[(unk(1,n),fmpq(-1,2)-fmpq(1,2*n*n)) for n in range(1 if sg>0 else 2,N+1)]
    if extra:
        u+=[(unk(2,3),fmpq(-1,8)-fmpq(1,18))]
        if sg>0:
            u+=[(unk(2,2),fmpq(-1,4)),([(fmpq(1,2),fmpq(1,2),{(2,0,0):fmpq(1),(0,2,0):fmpq(1),(0,0,2):fmpq(-1)})],fmpq(-1,4))]
    return u,fmpq(-1,2)-fmpq(1,2*(N+1)**2)
def parts(sg,N,extra,tabs):
    u,nxt=setu(sg,N,extra); n=len(u)
    nn=[inner(a,a,sg,tabs) for a,_ in u]
    b=arb_mat(n,n)
    for i in range(n):
        for j in range(i+1): b[i,j]=b[j,i]=inner(u[i][0],u[j][0],sg,tabs,1)
    B=b.inv(); W=arb_mat(n,n,[nn[i]*B[i,j]*nn[j] for i in range(n) for j in range(n)])
    return nn,[e for _,e in u],W,nxt
def negatives(nn,e,W,mu,rho):
    """number of negative pivots of the matrix minus rho (None if a sign is not decided)"""
    n=len(nn); M=[[mu*W[i,j]+((e[i]-rho)*nn[i] if i==j else 0) for j in range(n)] for i in range(n)]; neg=0
    for k in range(n):
        d=M[k][k]
        if d<0: neg+=1
        elif not d>0: return None
        for i in range(k+1,n):
            f=M[i][k]/d
            for j in range(k+1,n): M[i][j]-=f*M[k][j]
    return neg
def Hfun(f,mu):
    out=[]
    for a,b,P in f:
        Q={}
        for (i,j,k),c in P.items():
            for m,e in Hmono(i,j,k,a,b,mu).items(): Q[m]=Q.get(m,arb(0))+e*c
        out.append((a,b,Q))
    return out
def Vfun(f): return [(a,b,{(i,j,k-1):c for (i,j,k),c in P.items()}) for a,b,P in f]
def comb2(*tf):   # linear combination of functions
    d={}
    for t,f in tf:
        for a,b,P in f:
            Q=d.setdefault((str(a),str(b)),(a,b,{}))[2]
            for m,c in P.items(): Q[m]=Q.get(m,arb(0))+t*c
    return list(d.values())
def round_(v,digits):
    q=arb(v.mid()*arb(10)**digits).mid().floor().unique_fmpz(); return arb(fmpq(int(q),10**digits))
def enclose(sg,mu,psi,w,tabs,rho,below):
    """below: upper bound of the levels under E (None if E is the lowest). Returns dict with rigorous balls and bounds lo, hi for <1/r12> of the true eigenvector."""
    ip=lambda f,g:inner(f,g,sg,tabs)
    nn=ip(psi,psi); Hp=Hfun(psi,mu); th=ip(psi,Hp)/nn; Es=arb(round_(th,12))
    r=comb2((arb(1),Hp),(-Es,psi)); s2=ip(r,r)/nn; sig=s2.sqrt()
    d=arb(rho)-Es
    if below is not None: d=arb(d.lower()).min(arb((Es-below).lower()))
    if not d>sig: raise Refused("residual not below the distance")
    s=arb((sig/d).upper()); ssq=s*s; csq1=1-ssq
    # |E-Es| <= sig ; Kato-Temple: th - E <= var/(rho-th); th-E >= -var/(th-below)
    var=s2-(th-Es)**2; up=var/(arb(rho)-th); Elo=th-up; Ehi=th if below is None else th+var/(th-below)
    Vp=Vfun(psi); v=ip(psi,Vp)/nn
    eps=arb(1)/4; chi=arb((eps*2*(ssq*2+up)+ssq/(4*eps)).upper())       # 0 <= <s chi|V|s chi> <= chi
    g=comb2((arb(1),Vp),(-arb(v.mid()),psi))
    if w is None: corr=arb(0); gap=(ip(g,g)/nn).sqrt()
    else:
        corr=ip(w,r)/nn; res=comb2((arb(1),g),(-arb(1),Hfun(w,mu)),(Es,w)); dE=arb((Ehi-Es).abs_upper()).max(arb((Elo-Es).abs_upper()))
        extra=dE*(ip(w,psi)/nn).abs_upper()/1; gap=(ip(res,res)/nn).sqrt()+dE*(ip(w,w)/nn).sqrt()
        corr=corr+arb(0,extra.abs_upper())
    # c^2 v_phi = v - 2<g,s chi> - 2 vmid s^2 + <s chi V s chi>
    base=v-2*corr; e=2*gap*s
    lo=arb((base-e-2*v*ssq).lower()); hi=arb(((base+e+chi)/csq1).upper())
    return dict(E=(arb(Elo.lower()),arb(Ehi.upper())),sig=float(sig),d=float(d),s=float(s),v=float(v),corr=float(corr),gap=float(gap),lo=lo,hi=hi)
def fr(s): x=Fr(s); return fmpq(x.numerator,x.denominator)
def load(f): return [(fr(a),fr(b),{tuple(map(int,m.split(","))):arb(fmpq(int(c),10**45)) for m,c in P.items()}) for a,b,P in f]
CMP={}
def bound(c):
    st=c["state"]; sg=-1 if st=="T" else 1; mu=fr(c["mu"]); rho=fr(c["rho"])
    if CTRL=="rho": rho+=fmpq(1,200)
    if CTRL=="symmetry": sg=-sg
    if sg not in CMP: CMP[sg]=parts(sg,5,0,Tabs())
    nn,e,W,nxt=CMP[sg]; k=2 if st=="S" else 1
    if rho>nxt: raise Refused("rho above the next untouched level")
    n=negatives(nn,e,W,mu,rho)
    if n is None or n>k: raise Refused("%s levels of the comparison operator below rho, %d allowed"%(n,k))
    below=arb(-(1-5*mu/16)**2) if st=="S" else None          # energy of exp(-(1-5mu/16)(r1+r2)): upper bound of the ground level
    r=enclose(sg,mu,load(c["psi"]),load(c["w"]),Tabs(),rho,below); r["rho"]=arb(rho); peak(); return r
def chain(P):
    """P: list of (mu, bounds) with mu increasing. On [a,b] the difference D = eT'-eS' lies between L and U (concavity of eT, e1 and e1+eS)."""
    names=[]; sep=low=att=True; boxes=[]
    for (a,p),(b,q) in zip(P,P[1:]):
        A,B=arb(fmpq(a.numerator,a.denominator)),arb(fmpq(b.numerator,b.denominator)); G=p["G"]["hi"]-q["G"]["lo"]
        U=p["T"]["hi"]-q["S"]["lo"]+G; D=q["T"]["lo"]-p["S"]["hi"]-G; w=p["S"]["E"][0]-p["T"]["E"][1]; v=w-(B-A)*U
        sep=sep and bool(q["S"]["E"][1]<p["S"]["rho"]) and bool(q["T"]["E"][1]<p["T"]["rho"]) and bool(q["G"]["E"][1]<p["S"]["E"][0])
        low=low and (a==0 or bool(w>0)) and bool(v>0); att=att and (a==0 or bool(2*w+A*D>0)) and bool(2*v+B*D>0)
        names.append("LESS" if U<0 else "MORE" if D>0 else "OPEN"); boxes.append([str(a),str(b),float(D),float(U)])
    runs=[]
    for i,s in enumerate(names):
        if runs and runs[-1][0]==s: runs[-1][2]=str(P[i+1][0]); runs[-1][3]+=1
        else: runs.append([s,str(P[i][0]),str(P[i+1][0]),1])
    for s,a,b,n in runs: print("INTERVALS mu in [%s, %s], Z from %.4f to %s: triplet repels %s (%d intervals)"%(a,b,1/Fr(b),"infinity" if Fr(a)==0 else "%.4f"%(1/Fr(a)),s,n))
    print("BETWEEN THE POINTS up to mu = %s: levels isolated %s, triplet lower %s, nuclear attraction larger in the triplet %s"%(P[-1][0],sep,low,att))
    return runs,sep and low and att,boxes
def main():
    t=time.time(); C=json.load(open(sys.argv[1])); P={}; refused=0
    if CTRL in ("rho","symmetry","integral","swap"): C=[c for c in C if c["mu"] in ("1/2","1/3") and c["state"]!="G"]
    if CTRL=="gap": C=[c for c in C if not Fr(3,10)<Fr(c["mu"])<Fr(9,20)]
    for c in C:
        try: r=bound(c)
        except Refused as x: refused+=1; print("REFUSED mu %s %s: %s"%(c["mu"],c["state"],x),flush=True); continue
        m=Fr(c["mu"]); P.setdefault(m,{})[c["state"]]=r
        if 1/m in range(2,11): z=int(1/m); print("Z %d %s residual %.1e distance %.4f E [%.6f, %.6f] <1/r12> [%.6f, %.6f] hartree"%(z,c["state"],r["sig"],r["d"],*[z*z*float(x) for x in r["E"]],z*float(r["lo"]),z*float(r["hi"])),flush=True)
    good={}
    for z in (2,3):
        p=P.get(Fr(1,z),{})
        if "T" in p and "S" in p:
            more=(z==2) != (CTRL=="swap"); good[z]=bool(p["T"]["lo"]>p["S"]["hi"]) if more else bool(p["T"]["hi"]<p["S"]["lo"])
            print("STATEMENT Z = %d, triplet repels %s: %s"%(z,"more" if more else "less","proved" if good[z] else "NOT PROVED"))
    out=dict(refused=refused,states=[dict(mu=str(m),state=s,lo=float(r["lo"]),hi=float(r["hi"]),E=[float(x) for x in r["E"]]) for m in sorted(P) for s,r in P[m].items()])
    if CTRL in ("","gap"):
        z0=lambda v,e,rho:dict(lo=arb(v),hi=arb(v),E=(arb(e),arb(e)),rho=arb(rho))
        full=[(Fr(0),dict(T=z0(fmpq(137,729),fmpq(-5,8),fmpq(-5,9)),S=z0(fmpq(169,729),fmpq(-5,8),fmpq(-5,9)),G=z0(fmpq(5,8),-1,fmpq(-5,8))))]+[(m,P[m]) for m in sorted(P) if len(P[m])==3]
        for sg,v,u in ((-1,fmpq(137,729),unk(1,2)),(1,fmpq(169,729),unk(1,2)),(1,fmpq(5,8),unk(1,1))):       # first-order values, checked with the integrals above
            T=Tabs(); q=inner(u,u,sg,T,-1)/inner(u,u,sg,T)-arb(v)
            if not (q.contains(0) and q.rad()<1e-60): raise Refused("first-order value")
        print("states",len(C),"points with all three levels",len(full),"(with mu = 0)"); out["runs"],out["between"],out["boxes"]=chain(full)
    json.dump(out,open(sys.argv[2],"w"))
    if CTRL=="gap": print("CONTROL gap: %s"%("ACCEPTED" if all(r[0]!="OPEN" for r in out["runs"]) or any(r[0]=="LESS" and r[2]=="10/27" for r in out["runs"]) else "refused"))
    elif CTRL: print("CONTROL %s: %s"%(CTRL,"ACCEPTED" if any(good.values()) else "refused"))
    print("time %.0f s, peak %.0f MB"%(time.time()-t,peak()))
    if not CTRL: print("RESULT ok" if refused==0 and good=={2:True,3:True} and out["between"] else "RESULT FAILED")
main()
