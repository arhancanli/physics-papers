# norm_two.py : second program for the norm certificate, written separately from strands.cpp / norm_one.py. Standard library only, all decisions in the ring Z[sqrt d].
# A strand set X is a set of edges with 0 or 2 edges at every triangle. At a triangle v on X with the X-edges e, f and the third edge g, the two layers join e and f
# by one singlet (arrow of g not into v) or by two (arrow of g into v). So the weight of (D, X) is a sign times d^(-(number of singlets)/2), times d for every closed ring.
# usage: norm_two.py [closed] [open] [test]     closed: neighbour n of w closed; open: nothing closed (Section on the phase)
import sys,math
from array import array
def face(x,y): return [(0,x,y),(1,x,y),(0,x+1,y),(1,x+1,y-1),(0,x+1,y-1),(1,x,y-1)]
def around(v): t,x,y=v; return [(1,x,y),(1,x-1,y),(1,x,y-1)] if t==0 else [(0,x,y),(0,x+1,y),(0,x,y+1)]      # anticlockwise
pop=lambda z:bin(z).count("1")
class Patch:
    def __init__(s,faces):
        s.V=sorted({v for f in faces for v in face(*f)}); s.E=[]; ix={}
        for v in s.V:
            for u in around(v):
                k=frozenset((u,v))
                if k not in ix: ix[k]=len(s.E); s.E.append((v,u))                     # bit 1 of an edge: arrow into its end E[e][0]
        s.inc={v:[ix[frozenset((u,v))] for u in around(v)] for v in s.V}; s.legs=[e for e,(a,b) in enumerate(s.E) if b not in s.inc]; s.lm=sum(1<<e for e in s.legs)
        rows=[(sum(1<<e for e in s.inc[v]),sum(1 for e in s.inc[v] if s.E[e][0]!=v)&1) for v in s.V]; piv={}   # number of arrows into v is even
        for r,b in rows:
            for p,(q,c) in piv.items():
                if r>>p&1: r^=q; b^=c
            p=r.bit_length()-1
            for k in list(piv):
                if piv[k][0]>>p&1: piv[k]=(piv[k][0]^r,piv[k][1]^b)
            piv[p]=(r,b)
        s.sets=[0]
        for e in range(len(s.E)):
            if e not in piv:
                b=1<<e
                for p,(q,c) in piv.items():
                    if q>>e&1: b|=1<<p
                s.sets+=[x^b for x in s.sets]
        d0=sum(1<<p for p,(q,c) in piv.items() if c); s.cov=[d0^x for x in s.sets]
    def into(s,D,v,e): return (D>>e&1)==(s.E[e][0]==v)
    def strands(s,X):      # components: (leg, leg) or None, mask data for the third edges
        out=[]; todo={v for v in s.V if any(X>>e&1 for e in s.inc[v])}
        while todo:
            ends=[(e,v) for v in todo for e in s.inc[v] if X>>e&1 and s.E[e][1] not in s.inc]
            e,v=min(ends) if ends else (next(e for e in s.inc[min(todo)] if X>>e&1),min(todo)); first=e; plus=minus=rplus=rminus=0; n=nr=0; opened=bool(ends); e0,v0=e,v
            while True:
                todo.discard(v); i=s.inc[v].index(e); j=next(j for j in range(3) if j!=i and X>>s.inc[v][j]&1); g=s.inc[v][3-i-j]; n+=1; right=(j-i)%3!=1; nr+=right
                if s.E[g][0]==v: plus|=1<<g; rplus|=(1<<g)*right
                else: minus|=1<<g; rminus|=(1<<g)*right
                f=s.inc[v][j]; a,b=s.E[f]; u=b if a==v else a
                if u not in s.inc or u==v0: break
                e,v=f,u
            out.append(((first,f,v0,v) if opened else None,n,nr,plus,minus,rplus,rminus))
        return out
def prepare(P,w,n,flux=()):
    near=lambda X,v:any(X>>e&1 for e in P.inc[v]); out=[]
    for X in P.sets:
        if X==0 or (n is not None and near(X,n)): continue
        S=P.strands(X); out.append((X&P.lm,(w is not None and near(X,w),tuple(X>>e&1 for e in flux)),S,tuple(sorted((c[0][0],c[0][1]) for c in S if c[0]))))
    return out
def table(P,L,a,cov,signed):            # one leg pattern a: {(b,joined legs): [caps, {(through w, flux bits): {power of d^(-1/2): signed number of pairs}}]}
    T={}
    for xl,q,S,key in L:
        for D in cov:
            pw=0; sg=1; caps=0
            for c,m,nr,pl,mi,rp,rm in S:
                k=m+pop(D&pl)+pop(~D&mi); pw+=k
                if c is None: pw-=2; h=k//2
                elif P.into(D,c[2],c[0])==P.into(D,c[3],c[1]): caps+=1; h=(k-1)//2     # both ends free in the same layer: a pair state of norm sqrt d
                else: h=k//2
                if signed: sg*=(-1)**(h+nr-pop(D&rp)-pop(~D&rm))
            r=T.setdefault((a^xl,key),[caps,{}]); assert r[0]==caps; z=r[1].setdefault(q,{}); z[pw]=z.get(pw,0)+sg
    return T
TOP=30
def ring(d):
    def val(z):                        # sum of c * d^((TOP-k)/2) as p + q sqrt d
        p=q=0
        for k,c in z.items():
            m=TOP-k; assert m>=0
            if m&1: q+=c*d**(m//2)
            else: p+=c*d**(m//2)
        return p,q
    def neg(t): p,q=t; return (p<0 and q<=0) or (p<=0 and q<0) or (p<0<q and p*p>q*q*d) or (q<0<p and p*p<q*q*d)
    return val,neg
def rows(P,L,d,signed,fls):             # leg pattern after leg pattern: for every flux the rows (K, A) of the matrices of sums of moduli times norms, entries p + q sqrt d in the unit d^(-TOP/2)/coverings
    val,neg=ring(d); by={}
    for D in P.cov: by.setdefault(D&P.lm,[]).append(D)
    for a in sorted(by):
        out=[({},{}) for f in fls]; top=-99
        for (b,key),(caps,R) in table(P,L,a,by[a],signed).items():
            top=max(top,caps-min(min(z) for z in R.values()))
            for M,fl in zip(out,fls):
                for c in (0,1):
                    z={}
                    for (th,x),r in R.items():
                        if th==bool(c):
                            s=-1 if fl and sum(i*j for i,j in zip(fl,x))&1 else 1
                            for k,v in r.items(): z[k]=z.get(k,0)+s*v
                    p,q=val(z)
                    if neg((p,q)): p,q=-p,-q
                    for _ in range(caps): p,q=q*d,p
                    if p or q: o=M[c].get(b,(0,0)); M[c][b]=(o[0]+p,o[1]+q)
        yield a,out,top
def certify(P,L,d,signed,fls,etas,cls,swap=False):   # is (A + eta K) y <= eta y for one positive vector y, eta = num/den ?  yields flux, eta, floating value, exact answer, largest exponent. Two passes, so that only floating matrices are stored
    val,neg=ring(d); pats=sorted({D&P.lm for D in P.cov}); N=len(pats); ix={a:i for i,a in enumerate(pats)}; sq=math.sqrt(d); unit=cls*d**(TOP//2)
    fK=[array("d",bytes(8*N*N)) for f in fls]; fA=[array("d",bytes(8*N*N)) for f in fls]; top=-99
    for a,out,t in rows(P,L,d,signed,fls):
        top=max(top,t)
        for i,M in enumerate(out):
            K,A=M[::-1] if swap else M
            for F,R in ((fK[i],K),(fA[i],A)):
                for b,(p,q) in R.items(): F[ix[a]*N+ix[b]]=(p+q*sq)/unit
    Y={}
    for i in range(len(fls)):
        for num,den in etas:
            y=[1.]*N
            for _ in range(60):
                z=[sum((den*fA[i][r*N+c]/num+fK[i][r*N+c])*y[c] for c in range(N)) for r in range(N)]; m=max(z); y=[v/m+1e-6 for v in z]
            Y[i,num,den]=[int(v*10**6)+1 for v in y]
    del fK,fA; best={k:[-9e9,True] for k in Y}
    for a,out,t in rows(P,L,d,signed,fls):
        for (i,num,den),y in Y.items():
            K,A=out[i][::-1] if swap else out[i]; s=[-num*unit*y[ix[a]],0]
            for R,c in ((A,den),(K,num)):
                for b,(p,q) in R.items(): s[0]+=c*p*y[ix[b]]; s[1]+=c*q*y[ix[b]]
            r=best[i,num,den]; r[0]=max(r[0],1+(s[0]+s[1]*sq)/(num*unit*y[ix[a]])); r[1]=r[1] and neg(tuple(s))
    for (i,num,den),(v,good) in best.items(): yield fls[i],num,den,v,good,top
if __name__=="__main__":
    what=sys.argv[1:] or ["test","closed","open"]; Q=Patch([(0,0),(1,0),(0,1)]); H=Patch([(0,0)]); w,n=(0,1,0),(1,1,0); ok=True
    assert len(Q.V)==13 and len(Q.E)==24 and len(Q.legs)==9 and len(Q.cov)==2048 and len(H.cov)==64 and w in Q.V and n in around(w)
    third=[e for e,(a,b) in enumerate(Q.E) if b in Q.inc and sum(1 for f in ((0,0),(1,0),(0,1)) if a in face(*f) and b in face(*f))==1]; flux=[]
    for f in ((0,0),(1,0),(0,1)): flux.append(next(e for e in third if Q.E[e][0] in face(*f) and Q.E[e][1] in face(*f)))
    if "test" in what:                 # hexagon, spin 1/2: literal spin vectors against strands
        import random; random.seed(3); d=2; x={}; L=prepare(H,None,None); T={}
        for a in {D&H.lm for D in H.cov}:
            for (b,key),r in table(H,L,a,[D for D in H.cov if D&H.lm==a],True).items(): T[a,b,key]=r
        for a in {D&H.lm for D in H.cov}:
            o=[e for e in H.legs if not H.into(a,H.E[e][0],e)]
            for m in range(2**len(o)): x[a,tuple((m>>i)&1 for i in range(len(o)))]=random.gauss(0,1)
        psi={}
        for D in H.cov:
            a=D&H.lm; o=[e for e in H.legs if not H.into(a,H.E[e][0],e)]; pairs=[]
            for v in H.V:
                i=[k for k in range(3) if H.into(D,v,H.inc[v][k])]
                if i: k=i[0] if (i[1]-i[0])%3==1 else i[1]; pairs.append((H.inc[v][k],H.inc[v][(k+1)%3]))
            for m in range(2**len(o)):
                s=tuple((m>>i)&1 for i in range(len(o)))
                for r in range(2**len(pairs)):
                    c=dict(zip(o,s)); g=x[a,s]
                    for i,(e,f) in enumerate(pairs): t=r>>i&1; c[e]=t; c[f]=1-t; g*=(1 if t==0 else -1)/math.sqrt(2)
                    k=tuple(c[e] for e in range(len(H.E))); psi[k]=psi.get(k,0)+g
        left=sum(v*v for v in psi.values()); J=lambda s,t:(s==0 and t==1)-(s==1 and t==0); right=0.
        for (a,s),v in x.items(): right+=2*v*v
        for (a,b,key),(caps,R) in T.items():
            co=sum(c*2**(-k/2) for z in R.values() for k,c in z.items()); oa=[e for e in H.legs if not H.into(a,H.E[e][0],e)]; ob=[e for e in H.legs if not H.into(b,H.E[e][0],e)]
            for m in range(2**len(oa)):
                s=dict(zip(oa,((m>>i)&1 for i in range(len(oa)))))
                for r in range(2**len(ob)):
                    t=dict(zip(ob,((r>>i)&1 for i in range(len(ob))))); g=co; used=set()
                    for e,f in key:
                        used|={e,f}; p=s[e] if e in s else t[e]; q=s[f] if f in s else t[f]; g*=J(p,q) if (e in s)==(f in s) else (p==q)
                        if not g: break
                    if g and all(s[e]==t[e] for e in oa if e not in used): right+=g*x[a,tuple(s[e] for e in oa)]*x[b,tuple(t[e] for e in ob)]
        good=abs(left-right)<1e-9*left; ok&=good; print("test hexagon d = 2: spin vectors %.10f strands %.10f %s"%(left,right,"OK" if good else "FAIL"),flush=True)
    allflux=[(i,j,k) for i in (0,1) for j in (0,1) for k in (0,1)]
    for name,sg,d in (("d = 10",True,10),("d = 11",False,11),("all d >= 12",False,12)):       # d >= 12: all signs dropped, all exponents negative, so the check at 12 covers every larger d
        for mode in ("closed","open"):
            if mode not in what or (mode=="closed" and d==11): continue
            fls=allflux if mode=="open" and sg else [None]; etas={("closed",10):((1,62),(1,69)),("closed",12):((1,62),(1,80)),("open",10):((1,14),),("open",11):((1,18),),("open",12):((1,28),)}[mode,d]
            for fl,num,den,v,good,top in certify(Q,prepare(Q,w,n if mode=="closed" else None,flux if mode=="open" and sg else ()),d,sg,fls,etas,8):
                assert sg or top<0; ok&=good; print("%s, %s, flux %s: eta = %d/%d, weighted row sum / eta = %.4f, largest exponent %d: %s"%(name,"n closed" if mode=="closed" else "nothing closed",fl or "any",num,den,v,top,"proved" if good else "FAIL"),flush=True)
        if "closed" in what:
            for fl,num,den,v,good,top in certify(H,prepare(H,None,None),d,sg,[None],((7,10),),2,True): ok&=good and top<0; print("%s, hexagon: norm of rho/2 - 1 <= %.4f: %s"%(name,.7*v,"below 7/10, proved" if good else "FAIL"),flush=True)
    import resource; print("memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3)))
    print("RESULT norm_two",*what,"OK" if ok else "FAIL")
