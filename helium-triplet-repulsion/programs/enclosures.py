# PROGRAM B: standard library only. Bounds for <1/r12> and for the levels, for every state in vectors.json, and all steps between the points.
# H(mu) = -(D1+D2)/2 - 1/r1 - 1/r2 + mu/r12, mu = 1/Z, S states. Coordinates s = r1+r2, t = r2-r1, u = r12; volume u (s^2-t^2) ds dt du on |t| <= u <= s.
# Integrals: N!/P^(N+1) * sum_k C(N+k,k)(-Q/P)^k * 2 M(b+k), k+b even, M rational or with ln 2, pi^2; integers with outward rounding.
# usage: enclosures.py vectors.json OUT.json [control]      controls: rho symmetry integral swap gap
import sys,json,time,resource
from fractions import Fraction as Fr
from math import isqrt,comb,factorial
S=640; ONE=1<<S; CTRL=sys.argv[3] if len(sys.argv)>3 else ""
class Refused(Exception): pass
class Iv:
    def __init__(s,a,b=None):
        s.a=Fr(a); s.b=Fr(a if b is None else b)
        if s.a>s.b: raise Refused("empty interval")
    def r(s):  # outward rounding
        return Iv(Fr((s.a.numerator<<S)//s.a.denominator,ONE),Fr(-((-s.b.numerator<<S)//s.b.denominator),ONE))
    def __add__(s,o): o=iv(o); return Iv(s.a+o.a,s.b+o.b).r()
    def __neg__(s): return Iv(-s.b,-s.a)
    def __sub__(s,o): return s+(-iv(o))
    def __mul__(s,o): o=iv(o); p=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b); return Iv(min(p),max(p)).r()
    def __truediv__(s,o):
        o=iv(o)
        if o.a<=0<=o.b: raise Refused("division by an interval with 0")
        return s*Iv(1/o.b,1/o.a)
    __radd__=__add__; __rmul__=__mul__
    def __rsub__(s,o): return iv(o)-s
    def sqrt(s):
        if s.b<0: raise Refused("negative norm")
        a=max(s.a,Fr(0)); return Iv(Fr(isqrt(a.numerator*ONE*ONE//a.denominator),ONE),Fr(isqrt(s.b.numerator*ONE*ONE//s.b.denominator)+1,ONE))
    def mag(s): return max(abs(s.a),abs(s.b))
def iv(x): return x if isinstance(x,Iv) else Iv(x)
def atan_inv(n):   # lo, hi scaled
    lo=hi=0; k=0; x=ONE//n
    while True:
        t=ONE//(n**(2*k+1)*(2*k+1))
        if t==0: break
        if k%2==0: lo+=t; hi+=t+1
        else: lo-=t+1; hi-=t
        k+=1
    return lo-1,hi+1
a5,a239=atan_inv(5),atan_inv(239); PI=Iv(Fr(16*a5[0]-4*a239[1],ONE),Fr(16*a5[1]-4*a239[0],ONE)); PI2=PI*PI
l=sum(ONE//(k<<k) for k in range(1,S+10)); LN2=Iv(Fr(l,ONE),Fr(l+S+12,ONE))
Mc={}
def M(e,c,m):
    """int_0^1 y^m w_c(y)/(1-y^2)^e dy, w_c = (1-y^(c+1))/(c+1), w_-1 = -ln y. Scaled integers lo, hi"""
    v=Mc.get((e,c,m))
    if v: return v
    if e==0: x=Iv(Fr(1,(m+1)*(m+c+2)))
    elif c==-1: x=(PI2/8 if m==0 else PI2/24) if m<2 else mi(1,-1,m-2)-Fr(1,(m-1)**2)
    elif c%2: x=Iv(sum(Fr(1,m+2*i+1) for i in range((c+1)//2))/(c+1))
    elif c==0: x=(LN2 if m==0 else 1-LN2) if m<2 else mi(1,0,m-2)-Fr(1,(m-1)*m)
    else: x=(mi(1,0,m)+sum(Fr(1,m+2*i+2) for i in range(c//2)))/(c+1)
    if CTRL=="integral" and (e,c,m)==(1,-1,2): x=x*Fr(1001,1000)
    v=((x.a.numerator<<S)//x.a.denominator,-((-x.b.numerator<<S)//x.b.denominator)); Mc[e,c,m]=v; return v
def mi(e,c,m): v=M(e,c,m); return Iv(Fr(v[0],ONE),Fr(v[1],ONE))
qc={}; gc={}
def series(N,x):   # C(N+k,k) x^k, 0 <= x < 1, scaled lower and upper values, and an upper bound of the tail
    key=(N,x); v=qc.get(key)
    if v is None:
        v=[]; k=0; lo=hi=1<<(2*S)
        while True:
            v.append((lo>>S,(hi>>S)+1))
            if x==0: tail=0; break
            q=x*Fr(N+k+1,k+1)                      # ratio of the next term to this one, decreasing in k
            if q<Fr(9,10) and v[-1][1]<(ONE>>200): tail=int(v[-1][1]*10)+1; break
            lo=lo*q.numerator//q.denominator; hi=-((-hi*q.numerator)//q.denominator); k+=1
        qc[key]=(v,tail); v=(v,tail)
    return v
def Gs(e,c,N,b,x):
    key=(e,c,N,b,x); v=gc.get(key)
    if v is None:
        q,tail=series(N,x); lo=hi=0
        for k in range(b%2,len(q),2):
            m=M(e,c,b+k); lo+=(q[k][0]*m[0])>>S; hi+=((q[k][1]*m[1])>>S)+1
        v=(2*lo,2*(hi+2*tail+2)); gc[key]=v      # M <= pi^2/8 < 2
    return v
def form(F,G,e):
    """int F G /(u (s^2-t^2))^e over the domain"""
    tot=Iv(0)
    for (p,q,A,da) in F:
        for (p2,q2,B,db) in G:
            P=p+p2; Q=q+q2; x=abs(Q)/P; acc={}
            for (a,b,c),f in A.items():
                for (a2,b2,c2),g in B.items():
                    k=(a+a2,b+b2,c+c2-e); acc[k]=acc.get(k,0)+f*g
            lo=hi=0; Pn,Pd=P.numerator,P.denominator
            for (a,b,c),f in acc.items():
                if f==0 or (x==0 and b%2): continue
                N=a+b+c+2-2*e
                if N<0 or c<-1: raise Refused("divergent integral")
                g=Gs(e,c,N,b,x); f*=factorial(N)*Pd**(N+1)
                if Q>0 and b%2: f=-f
                h=(f*g[0],f*g[1]) if f>0 else (f*g[1],f*g[0]); d=Pn**(N+1); lo+=h[0]//d; hi+=-((-h[1])//d)
            tot=tot+Iv(Fr(lo,ONE*da*db),Fr(hi,ONE*da*db))
    return tot
def lin(*tf):
    D={}
    for t,F in tf:
        for p,q,A,d in F:
            E=D.setdefault((p,q),{}); w=Fr(t)/d
            for m,c in A.items(): E[m]=E.get(m,0)+c*w
    return [norm(p,q,E) for (p,q),E in D.items()]
def norm(p,q,E):
    E={m:Fr(c) for m,c in E.items() if c!=0}; d=1
    from math import lcm
    for c in E.values(): d=lcm(d,c.denominator)
    return (p,q,{m:int(c*d) for m,c in E.items()},d)
def convert(f,sg,scale=10**45):
    """f(r1,r2,r12)+sg f(r2,r1) in s,t,u"""
    out=[]
    for al,be,P in f:
        al,be=Fr(al),Fr(be); p,q=(al+be)/2,(be-al)/2; E={}
        for m,c in P.items():
            i,j,k=map(int,m.split(",")) if isinstance(m,str) else m; c=Fr(int(c),scale) if isinstance(c,str) else Fr(c)
            for x in range(i+1):
                for y in range(j+1):
                    key=(i+j-x-y,x+y,k); E[key]=E.get(key,0)+c*Fr(comb(i,x)*comb(j,y)*(-1)**x,2**(i+j))
        out+=[(1,[norm(p,q,E)]),(sg,[norm(p,-q,{(a,b,c):v*(-1)**b for (a,b,c),v in E.items()})])]
    return lin(*out)
def mul(F,poly):
    out=[]
    for p,q,A,d in F:
        E={}
        for (a,b,c),v in A.items():
            for (x,y,z),w in poly.items(): k=(a+x,b+y,c+z); E[k]=E.get(k,0)+v*w
        out.append(norm(p,q,{k:Fr(v)/d for k,v in E.items()}))
    return out
def dif(F,var):
    out=[]
    for p,q,A,d in F:
        E={}; ex=(p,q,0)[var]
        for m,v in A.items():
            if m[var]: k=list(m); k[var]-=1; k=tuple(k); E[k]=E.get(k,0)+v*m[var]
            if ex: E[m]=E.get(m,0)-ex*v
        out.append(norm(p,q,{k:Fr(v)/d for k,v in E.items()}))
    return out
W={(2,0,0):1,(0,2,0):-1}; WU={(2,0,1):1,(0,2,1):-1}
def Phi(F,mu,lam):
    """u (s^2-t^2) (H - lam) F"""
    Fs,Ft,Fu=(dif(F,i) for i in range(3))
    return lin((-1,mul(lin((1,dif(Fs,0)),(1,dif(Ft,1)),(1,dif(Fu,2))),WU)),(-4,mul(Fs,{(1,0,1):1})),(4,mul(Ft,{(0,1,1):1})),(-2,mul(Fu,W)),
        (-2,mul(dif(Fs,2),{(1,0,2):1,(1,2,0):-1})),(-2,mul(dif(Ft,2),{(2,1,0):1,(0,1,2):-1})),(-4,mul(F,{(1,0,1):1})),(mu,mul(F,W)),(-Fr(lam),mul(F,WU)))
def count_below(sg,mu,rho,N=4):
    """number of levels of the comparison operator h0 + mu sum |u_i>(b^-1)<u_j| below rho; H >= this operator"""
    if rho>Fr(-1,2)-Fr(1,2*(N+1)**2): raise Refused("rho above the next untouched level")
    U=[];e=[]
    for n in range(1 if sg>0 else 2,N+1):
        U.append(convert([(Fr(1),Fr(1,n),{(0,j,0):Fr((-1)**j*comb(n,j+1)*2**j,n**j*factorial(j)) for j in range(n)})],sg)); e.append(Fr(-1,2)-Fr(1,2*n*n))
        r=Phi(U[-1],0,e[-1])
        if any(A for _,_,A,_ in r): raise Refused("not an eigenfunction")   # exact check: (h0 - e) u = 0 as polynomials
    n=len(U); nn=[form(u,mul(u,WU),0) for u in U]
    # inertia of [[ (e-rho) nn , nn ],[ nn , -b/mu ]] : Schur complement in the second block gives (e-rho)nn + mu nn b^-1 nn; the block -b/mu has n negative squares
    X=[[Iv(0) for _ in range(2*n)] for _ in range(2*n)]
    for i in range(n):
        X[n+i][n+i]=(e[i]-rho)*nn[i]; X[n+i][i]=X[i][n+i]=nn[i]
        for j in range(n): X[i][j]=-(form(U[i],mul(U[j],{(2,0,2):1,(0,2,2):-1}),0)/mu)
    neg=0
    for k in range(2*n):
        d=X[k][k]
        if d.b<0: neg+=1
        elif d.a<=0: raise Refused("sign not decided")
        for i in range(k+1,2*n):
            f=X[i][k]/d
            for j in range(k+1,2*n): X[i][j]=X[i][j]-f*X[k][j]
    return neg-n
def bound(c):
    mu=Fr(c["mu"]); st=c["state"]; sg=-1 if st=="T" else 1; rho=Fr(c["rho"])
    if CTRL=="rho" : rho=rho+Fr(1,200)
    if CTRL=="symmetry": sg=-sg
    k=count_below(sg,mu,rho,5); want=2 if st=="S" else 1
    if k>want: raise Refused("%d levels of the comparison operator below rho, %d allowed"%(k,want))
    psi=convert(c["psi"],sg); w=convert(c["w"],sg); nn=form(psi,mul(psi,WU),0); th=form(psi,Phi(psi,mu,0),0)/nn
    lam=Fr(round((th.a+th.b)/2*10**12),10**12); r=Phi(psi,mu,lam); sig=(form(r,r,1)/nn).sqrt()
    d=rho-lam
    if st=="S":       # ground level below -(1-5mu/16)^2, trial function exp(-(1-5mu/16) s)
        a=1-5*mu/16; g=[(a,Fr(0),{(0,0,0):1},1)]; low=(form(g,Phi(g,mu,0),0)/form(g,mul(g,WU),0)).b
        if not low<lam-sig.b: raise Refused("no second level")
        d=min(d,lam-low)
    if not d>sig.b: raise Refused("residual %.2e not below the distance %.2e"%(sig.b,d))
    s=sig.b/d; s2=s*s
    dE=(abs((th-lam).mag())+s*sig.b)/(1-s2)                       # |E - lam|
    fHf=s*sig.b+(lam+2)*s2; chi=(Iv(2*fHf)*s2).sqrt().b           # <f,f/r12> <= |f| |grad f| , T <= 2(H+2)
    v=form(psi,mul(psi,W),0)/nn; v0=max(Fr(0),Fr(round(v.a*10**12),10**12))
    res=lin((1,mul(psi,{(2,0,0):1,(0,2,0):-1,(2,0,1):-v0,(0,2,1):v0})),(-1,Phi(w,mu,lam)))
    gap=(form(res,res,1)/nn).sqrt().b+dE*(form(w,mul(w,WU),0)/nn).sqrt().b
    cor=form(w,r,0)/nn; x=dE*(form(w,mul(psi,WU),0)/nn).mag(); base=v-2*cor; err=2*(x+gap*s)
    lo=base.a-err-2*v0*s2; hi=(base.b+err+chi)/(1-s2)
    if not lo<hi: raise Refused("empty")
    return dict(mu=mu,rho=rho,lo=lo,hi=hi,E=(lam-dE,lam+dE),sig=float(sig.b),d=float(d),s=float(s))
FIRST={"T":Fr(137,729),"S":Fr(169,729),"G":Fr(5,8)}       # <1/r12> at mu = 0
def at_zero():
    """the state mu = 0: products of hydrogen functions; the first-order values are checked with the integrals of this program"""
    for nm,n,sg in (("T",2,-1),("S",2,1),("G",1,1)):
        u=convert([(Fr(1),Fr(1,n),{(0,j,0):Fr((-1)**j*comb(n,j+1)*2**j,n**j*factorial(j)) for j in range(n)})],sg); x=form(u,mul(u,W),0)/form(u,mul(u,WU),0)
        if not (x.a<=FIRST[nm]<=x.b and x.b-x.a<Fr(1,10**20)): raise Refused("first-order value "+nm)
    return {k:dict(lo=FIRST[k],hi=FIRST[k],E=(e,e),rho=r) for k,e,r in (("T",Fr(-5,8),Fr(-5,9)),("S",Fr(-5,8),Fr(-5,9)),("G",Fr(-1),Fr(-5,8)))}
def chain(P):
    """P[mu][state]. Intervals [a,b] in mu. F = e1+eS (two lowest singlet levels), eT and e1 are concave, all levels increase with mu; D = eT'-eS'.
    U >= D >= L on [a,b]: U = T'(a)-S'(b)+G'(a)-G'(b), L = T'(b)-S'(a)-G'(a)+G'(b)."""
    X=sorted(P); runs=[]; boxes=[]; att=low=iso=True
    for a,b in zip(X,X[1:]):
        p,q=P[a],P[b]; g=p["G"]["hi"]-q["G"]["lo"]
        U=p["T"]["hi"]-q["S"]["lo"]+g; L=q["T"]["lo"]-p["S"]["hi"]-g; w=p["S"]["E"][0]-p["T"]["E"][1]
        iso&=q["S"]["E"][1]<p["S"]["rho"] and q["T"]["E"][1]<p["T"]["rho"] and q["G"]["E"][1]<p["S"]["E"][0]
        w2=w-(b-a)*U; low&=(w>0 or a==0) and w2>0                    # eS-eT > 0 at both ends of a linear lower bound
        att&=(2*w+a*L>0 or a==0) and 2*w2+b*L>0                       # Z(A_T-A_S)/Z^2 = mu D + 2 (eS-eT)
        s="LESS" if U<0 else "MORE" if L>0 else "OPEN"; boxes.append([str(a),str(b),float(L),float(U)])
        if runs and runs[-1][0]==s: runs[-1][2]=b; runs[-1][3]+=1
        else: runs.append([s,a,b,1])
    for s,a,b,n in runs: print("INTERVALS mu in [%s, %s], Z from %.4f to %s: triplet repels %s (%d intervals)"%(a,b,1/b,"infinity" if a==0 else "%.4f"%(1/a),s,n))
    print("BETWEEN THE POINTS up to mu = %s: levels isolated %s, triplet lower %s, nuclear attraction larger in the triplet %s"%(X[-1],iso,low,att))
    return [[r[0],str(r[1]),str(r[2]),r[3]] for r in runs],bool(iso and low and att),boxes
def main():
    t=time.time(); C=json.load(open(sys.argv[1])); P={}; refused=0
    if CTRL in ("rho","symmetry","integral","swap"): C=[c for c in C if c["mu"] in ("1/2","1/3") and c["state"]!="G"]
    if CTRL=="gap": C=[c for c in C if not Fr(3,10)<Fr(c["mu"])<Fr(9,20)]
    for c in C:
        try: r=bound(c)
        except Refused as x: refused+=1; print("REFUSED mu %s %s: %s"%(c["mu"],c["state"],x),flush=True); continue
        P.setdefault(Fr(c["mu"]),{})[c["state"]]=r
        if 1/Fr(c["mu"]) in range(2,11): z=int(1/Fr(c["mu"])); print("Z %d %s rho %.5f residual %.1e distance %.4f E [%.6f, %.6f] <1/r12> [%.6f, %.6f] hartree"%(z,c["state"],float(r["rho"]),float(r["sig"]),float(r["d"]),*[z*z*float(e) for e in r["E"]],z*float(r["lo"]),z*float(r["hi"])),flush=True)
    good={}
    for z in (2,3):
        p=P.get(Fr(1,z),{})
        if "T" in p and "S" in p:
            lo,hi=p["T"]["lo"]-p["S"]["hi"],p["T"]["hi"]-p["S"]["lo"]; more=(z==2) != (CTRL=="swap"); ok=bool(lo>0 if more else hi<0); good[z]=ok
            print("STATEMENT Z = %d, triplet repels %s: %s"%(z,"more" if more else "less","proved" if ok else "NOT PROVED"))
    out=dict(refused=refused,states=[dict(mu=str(m),state=s,lo=float(r["lo"]),hi=float(r["hi"]),E=[float(e) for e in r["E"]]) for m in sorted(P) for s,r in P[m].items()])
    if CTRL in ("","gap"):
        full={m:p for m,p in P.items() if len(p)==3}; full[Fr(0)]=at_zero(); print("states",len(C),"points with all three levels",len(full),"(with mu = 0)"); out["runs"],out["between"],out["boxes"]=chain(full)
    json.dump(out,open(sys.argv[2],"w"))
    if CTRL=="gap": print("CONTROL gap: %s"%("ACCEPTED" if all(r[0]!="OPEN" for r in out["runs"]) or any(r[0]=="LESS" and r[2]=="10/27" for r in out["runs"]) else "refused"))
    elif CTRL: print("CONTROL %s: %s"%(CTRL,"ACCEPTED" if any(good.values()) else "refused"))
    print("time %.0f s, peak %.0f MB"%(time.time()-t,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=="darwin" else 2**10)))
    if not CTRL: print("RESULT ok" if refused==0 and good=={2:True,3:True} and out["between"] else "RESULT FAILED")
main()
