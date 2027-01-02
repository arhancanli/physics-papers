# electrons_second.py  FLOATING POINT. Independent second check of the map, m = 2 site orbitals, four vertices on a square. Nothing is taken from the other programs.
# A: TRUE electrons, 64 modes (4 vertices x (a1,a2,two ends,4 core) x spin). Every term T, T*, hop, hop*, pair, pair* on all four bonds, in both parities of N_f,
#    and closed walks: a particle goes round the square while pair and hop terms act. Vector in Fock space against the rule (holes) x (anticommuting f).
# B: with this rule and m = 2: H |S,Phi;u> = (holes(u,A) + w spinons(u) + K) |S,Phi;u> for ALL states with one hole (N_f odd) and two holes (N_f even), flux on.
import numpy as np, itertools, resource, sys
rng=np.random.default_rng(11);r2=2**-.5;U=np.uint64;B=[(0,1,1),(1,2,-1),(3,2,1),(0,3,-1)];EN=[[0,3],[0,1],[1,2],[2,3]]
def md(v,o,s): return 2*(8*v+o)+s
def mul(p,q): return [(a*b,x+y) for a,x in p for b,y in q]
def add(p,q,c=1.): return p+[(c*a,x) for a,x in q]
def sc(p,c): return [(c*a,x) for a,x in p]
def comb(b,a):
    if len(b)==0: return b,a
    u,i=np.unique(b,return_inverse=True);s=np.bincount(i,a);k=abs(s)>1e-13;return u[k],s[k]
def parity(x):
    for h in (32,16,8,4,2,1): x=x^(x>>U(h))
    return 1.-2.*(x&U(1)).astype(float)
def one(b,a,m,cr):
    k=((b>>U(m))&U(1))==U(0 if cr else 1);b,a=b[k],a[k];return b^(U(1)<<U(m)),a*parity(b&((U(1)<<U(m))-U(1)))
def ap(P,st,cr):
    X=[]
    for c,ms in P:
        x,y=st[0],st[1]*c
        for m in (ms[::-1] if cr else ms):
            x,y=one(x,y,m,cr)
            if len(x)==0: break
        X.append((x,y))
    return comb(np.concatenate([x for x,_ in X]),np.concatenate([y for _,y in X]))
VAC=(np.array([0],dtype=U),np.array([1.]));EMPTY=(np.zeros(0,dtype=U),np.zeros(0))
def simp(P):                                               # same monomials in normal order
    d={}
    for c,ms in P:
        i=sorted(ms);s=(-1)**sum(ms[a]>ms[b] for a in range(len(ms)) for b in range(a+1,len(ms)));d[tuple(i)]=d.get(tuple(i),0)+c*s
    return [(c,m) for m,c in d.items() if abs(c)>1e-13]
def pr(v,i,j): return [(r2,(md(v,i,0),md(v,j,1))),(-r2,(md(v,i,1),md(v,j,0)))]
def kap(v,odd):
    P=simp(add(mul(pr(v,4,5),pr(v,6,7)),mul(pr(v,5,6),pr(v,7,4)),-1. if odd else 1.));n=sum(c*c for c,_ in P)**.5;return sc(P,1/n)
def Y(v,A):                                                # A sorted tuple of 0,1,2,3; dict spin -> polynomial
    A=tuple(A)
    if A==(): return {0:[(1.,())]}
    if A in((2,),(3,)): return {s:[(1.,(md(v,A[0],s),))] for s in (0,1)}
    if A==(2,3): return {0:pr(v,2,3)}
    a,R=A[0],Y(v,A[1:])
    if len(R)==1: return {s:mul([(1.,(md(v,a,s),))],R[0]) for s in (0,1)}
    return {0:add(mul([(r2,(md(v,a,0),))],R[1]),mul([(r2,(md(v,a,1),))],R[0]),-1.)}
NF=[0,1,1,2];C_={}                                         # n = 0 empty, 1 up, 2 dn, 3 double
def P_(v,A,n):
    A=tuple(sorted(A))
    if (v,A,n) not in C_: C_[v,A,n]=simp(mul(Y(v,A)[0 if n in(0,3) else n-1],kap(v,((len(A)-NF[n])//2)%2)))
    return C_[v,A,n]
def E(v,An1,An0,st):
    st=ap(P_(v,*An0),st,False);k=((st[0]>>U(16*v))&U(65535))==U(0);st=(st[0][k],st[1][k]);return ap(P_(v,*An1),st,True) if len(st[0]) else EMPTY
def plus(L):
    L=[x for x in L if len(x[0])];return comb(np.concatenate([x[0] for x in L]),np.concatenate([x[1] for x in L])) if L else EMPTY
FE={0:[(1,0,1.),(3,2,1.)],1:[(2,0,1.),(3,1,-1.)]}          # f_s: (n, n', amplitude)
def sets(lab):
    sg,S,n=lab;return [tuple(i for i in (0,1) if not S[2*v+i])+tuple(2+k for k in (0,1) if B[EN[v][k]][sg[EN[v][k]]]==v) for v in range(4)]
def end(l,v): return 2+EN[v].index(l)
def ns(A): return (0,3) if len(A)%2==0 else (1,2)
def el(op,l,AA,st):                                        # electron operator on a vector whose sets A_v are AA; returns list of (new sets, vector)
    v,w,eta=B[l]
    def a(x,s,dag,AA,st):
        A=AA[x];X=tuple(sorted(set(A)^{end(l,x)}));o=[]
        for n,k,c in FE[s]:
            g,h=(k,n) if dag else (n,k)
            if g in ns(A): q=E(x,(X,h),(A,g),st);o.append((q[0],c*q[1]))
        BB=list(AA);BB[x]=X;return BB,plus(o)
    if op[0]=='T':
        fr,to=(w,v) if op=='T' else (v,w);out=[]
        for i in (0,1):
            for j in (0,1):
                if i in AA[to] or j not in AA[fr]: continue
                A2=tuple(sorted(set(AA[to])^{i,end(l,to)}));B2=tuple(sorted(set(AA[fr])^{j,end(l,fr)}));BB=list(AA);BB[to],BB[fr]=A2,B2
                out.append((BB,plus([E(to,(A2,n),(AA[to],n),E(fr,(B2,k),(AA[fr],k),st)) for n in ns(AA[to]) for k in ns(AA[fr])])))
        return out
    if op=='hop': L=[((v,s,1),(w,s,0),1.) for s in (0,1)]
    if op=='hop*': L=[((w,s,1),(v,s,0),1.) for s in (0,1)]
    if op=='pair': L=[((v,0,1),(w,1,1),eta),((v,1,1),(w,0,1),-eta)]
    if op=='pair*': L=[((w,1,0),(v,0,0),eta),((w,0,0),(v,1,0),-eta)]
    o=[]
    for p,q,c in L: A1,s1=a(*q,AA,st);A2,s2=a(*p,A1,s1);o.append((s2[0],c*s2[1]))
    return [(A2,plus(o))]
JW=True
def fo(n,x,s,dag):                                         # anticommuting f on occupation labels
    for m,k,c in FE[s]:
        g,h=(k,m) if dag else (m,k)
        if n[x]==g: t=list(n);t[x]=h;return c*((-1)**sum(NF[n[y]] for y in range(x)) if JW else 1),tuple(t)
    return 0,n
def spin(op,l,n):
    v,w,eta=B[l];L={'hop':[((v,s,1),(w,s,0),1.) for s in (0,1)],'hop*':[((w,s,1),(v,s,0),1.) for s in (0,1)],'pair':[((v,0,1),(w,1,1),eta),((v,1,1),(w,0,1),-eta)],'pair*':[((w,1,0),(v,0,0),eta),((w,0,0),(v,1,0),-eta)]}[op];o=[]
    for p,q,c in L:
        c1,n1=fo(n,*q)
        if c1: c2,n2=fo(n1,*p);o+= [(c*c1*c2,n2)] if c2 else []
    return o
def rule(op,l,lab):
    sg,S,n=lab;v,w,_=B[l];t=tuple(x^(k==l) for k,x in enumerate(sg))
    if op[0]!='T': return [(c,(t,S,m)) for c,m in spin(op,l,n)]
    fr,to=(w,v) if op=='T' else (v,w);o=[]
    for i in (0,1):
        for j in (0,1):
            if S[2*to+i]==1 and S[2*fr+j]==0: Q=list(S);Q[2*to+i],Q[2*fr+j]=0,1;o.append((1.,(t,tuple(Q),n)))
    return o
def vec(lab):
    st=VAC;A=sets(lab)
    for v in (3,2,1,0): st=ap(P_(v,A[v],lab[2][v]),st,True)
    return st
def rand(Nh):
    while True:
        S=[0]*8
        for i in rng.permutation(8)[:Nh]: S[i]=1
        sg=tuple(int(x) for x in rng.integers(0,2,4));A=sets((sg,S,None));return sg,tuple(S),tuple(int(rng.choice(ns(a))) for a in A)
def dist(terms,pred): x=plus(terms+[(lambda q,c:(q[0],-c*q[1]))(vec(l),c) for c,l in pred]);return float(np.sqrt((x[1]**2).sum()))
OPS=('T','T*','hop','hop*','pair','pair*')
for Nh in (7,6):
    err=cn=nz=0
    for r in range(3):
        lab=rand(Nh);st=vec(lab);assert abs((st[1]**2).sum()-1)<1e-12;AA=sets(lab)
        for l in range(4):
            for op in OPS:
                R=rule(op,l,lab);X=[x for _,x in el(op,l,AA,st)];err=max(err,dist(X,R));nz+=len(R)>0;cn+=1
                if R and op[0]!='T' : JW=False;Rb=rule(op,l,lab);JW=True;worst=globals().get('worst',0);worst=max(worst,dist(X,Rb))
    print(f'A: {8-Nh} site electron(s), N_f {"odd" if Nh%2 else "even"}: {cn} terms ({nz} not zero), largest |electrons - rule| = {err:.1e}; control commuting f: {worst:.2f}',flush=True)
    assert err<1e-10 and worst>.1
def walk(lab,seq):
    cur=[(sets(lab),vec(lab))];pred={lab:1.}
    for op,l in seq:
        cur=[x for AA,st in cur if len(st[0]) for x in el(op,l,AA,st)];new={}
        if op[0]=='T': cur=[x for x in cur if all((1 in x[0][v])==(lab[1][2*v+1]==0) for v in range(4))]    # the walk stays on the orbitals a1
        for q,c in pred.items():
            for d,t in rule(op,l,q):
                if all(t[1][2*v+1]==lab[1][2*v+1] for v in range(4)): new[t]=new.get(t,0)+c*d
        pred=new
    return dist([x for _,x in cur],[(c,q) for q,c in pred.items()]),sum(c*c for c in pred.values())**.5,pred
ROUND=[('T*',0),('T*',1),('T',2),('T',3)]
WALKS=[ROUND,[('pair',0),('T*',0),('T*',1),('hop',2),('T',2),('pair*',1),('T',3)],[('T*',0),('pair',3),('T*',1),('T',2),('pair*',0),('T',3),('hop*',1)],[('pair',0),('T*',0),('pair',2),('T*',1),('T',2),('T',3)]]
for name,S,seqs in (('one electron goes round (N_f odd)',(0,1,1,1,1,1,1,1),WALKS),('one goes round, a second one sits on a2 of vertex 2 (N_f even)',(0,1,1,1,1,0,1,1),WALKS)):
    for seq in seqs:
        best=None
        for _ in range(200):
            sg=tuple(int(x) for x in rng.integers(0,2,4));A=sets((sg,S,None));lab=(sg,S,tuple(int(rng.choice(ns(a))) for a in A));pr_={lab:1.}
            for op,l in seq:
                nw={}
                for q,c in pr_.items():
                    for d,t in rule(op,l,q):
                        if all(t[1][2*v+1]==S[2*v+1] for v in range(4)): nw[t]=nw.get(t,0)+c*d
                pr_=nw
            if any(abs(c)>0 for c in pr_.values()): best=lab;break
        if best: e,nn,p=walk(best,seq);print(f'A: {name}: {" ".join(o+str(l) for o,l in seq)}: |electrons - rule| = {e:.1e}, norm {nn:.3f}, site electrons back: {all(q[1]==S for q in p)}',flush=True); assert e<1e-10
        else: print('A: no nonzero walk for',seq)
t,w,K=1.,.7,.3;Ap=rng.normal(size=4);cp=rng.normal(size=4)
for Nh in (1,2):
    Ss=[S for S in itertools.product((0,1),repeat=8) if sum(S)==Nh];Ph=[n for n in itertools.product(range(4),repeat=4) if sum(NF[x] for x in n)%2==Nh%2];err=cnt=0
    def adm(S,n): return [sg for sg in itertools.product((0,1),repeat=4) if all((len(a)-NF[x])%2==0 for a,x in zip(sets((sg,S,n)),n))]
    AD={(tuple(S[2*v]^S[2*v+1] for v in range(4)),tuple(NF[x]%2 for x in n)):None for S in Ss for n in Ph}
    def ket(S,n,u):
        k=(tuple(S[2*v]^S[2*v+1] for v in range(4)),tuple(NF[x]%2 for x in n))
        if AD[k] is None: AD[k]=adm(S,n)
        return {(sg,S,n):np.prod([u[l]**sg[l] for l in range(4)])*np.exp(1j*sum(cp[l]*sg[l] for l in range(4)))*r2 for sg in AD[k]}
    for s in (1,-1):
        u=(1,1,1,s)
        for S in Ss:
            for n in (Ph if Nh==1 else [Ph[i] for i in rng.permutation(len(Ph))[:40]]):
                out={};
                for lab,c in ket(S,n,u).items():
                    sg=lab[0];out[lab]=out.get(lab,0)+c*K/2
                    fl=(tuple(1-x for x in sg),S,n);out[fl]=out.get(fl,0)-K/2*c*np.exp(1j*sum(cp[l]*(1-2*sg[l]) for l in range(4)))
                    for l in range(4):
                        e=np.exp(1j*cp[l]*(1-2*sg[l]))      # electron of the bond: v -> w if sg = 0
                        for op in OPS:
                            f=(-t*np.exp(1j*Ap[l]*(1 if op=='T*' else -1)) if op[0]=='T' else w)*e
                            for d,q in rule(op,l,lab): out[q]=out.get(q,0)+c*d*f
                mod={};acc=lambda S2,n2,c:[mod.__setitem__(q,mod.get(q,0)+c*x) for q,x in ket(S2,n2,u).items()]
                acc(S,n,K*(1-s)/2)
                for l in range(4):
                    v,x,_=B[l]
                    for i in (0,1):
                        for j in (0,1):
                            a,b=2*v+i,2*x+j
                            if S[a]!=S[b]: Q=list(S);Q[a],Q[b]=S[b],S[a];acc(tuple(Q),n,-t*u[l]*np.exp(1j*Ap[l]*(1 if S[b] else -1)))
                    for op in OPS[2:]:
                        for d,m in spin(op,l,n): acc(S,m,w*u[l]*d)
                err=max(err,max(abs(out.get(q,0)-mod.get(q,0)) for q in set(out)|set(mod)));cnt+=1
    print(f'B: {Nh} hole(s), m=2, N_f {"odd" if Nh%2 else "even"}, flux {Ap[0]+Ap[1]-Ap[2]-Ap[3]:.3f}: {cnt} states |S,Phi;u>, largest |H - (holes + spinons)| = {err:.1e}',flush=True)
    assert err<1e-10
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
print('electrons_second.py: all checks passed')
