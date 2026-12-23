#!/usr/bin/env python3
"""PROGRAM A. Exact rational verification of the finite Moore-Read certificate (bosons, planar limit). No floating point enters a decision.
Conventions: a_m = sqrt(m!) c_m, [a_i,a^dag_j] = i! delta_ij (a^dag_m creates z^m).  Tt_p = sum_{i+j+k=p} p!/(i!j!k!) a_i a_j a_k, T_p = Tt_p/sqrt(6 3^p p!).
States are integer/rational amplitude vectors in |o> = prod a^dag_{o_i}|0>, <o|o> = prod o_i! prod mult!.
K = 3 int d^2a/pi (sum_r F_r^dag F_r translated) = eta H + L4(K4)+L5(K5)+L6(K6): normal ordering formulas.
Checks (F1), (F2), (F3) of Section 8 of the paper.  The certificate lists eps_{n,D}; the program uses del_{n,D} = eps_{n,D}/lam_n with the
fixed constants lam_5 = 33/50, lam_6 = 61/100 and tests (F1) with del H_n itself, so no eigenvalue bound for H_n is needed.
usage: progA.py cert.json.gz [--break] [--selftest Dmax]"""
import sys,json,gzip,math,time
from fractions import Fraction as Fr
from collections import defaultdict
import flint
from flint import fmpz_mat,fmpq_mat,fmpq,arb,nmod_mat
flint.ctx.prec=160; f=math.factorial; t0=time.time()
cert=json.load(gzip.open(sys.argv[1],'rt')); LAMN={5:Fr(33,50),6:Fr(61,100)}; brk='stat' if '--break' in sys.argv else ''
th=Fr(cert['theta']); cap={4:cert['cap5'],5:cert['cap5'],6:cert['cap6']}; ok=True; why=[]
def fail(m):
    global ok; ok=False; why.append(m)
if not 0<th<1: fail('theta')
Sc={}
def states(n,M):
    if (n,M) in Sc: return Sc[n,M]
    out=[]
    def rec(k,lo,rem,cur):
        if k==0:
            if rem==0: out.append(tuple(cur))
            return
        for x in range(lo,rem//k+1): rec(k-1,x,rem-x,cur+[x])
    if M>=0: rec(n,0,M,[])
    Sc[n,M]=(out,{o:i for i,o in enumerate(out)}); return Sc[n,M]
mult=lambda o: math.prod(f(o.count(x)) for x in set(o))
nrm=lambda o: math.prod(f(x) for x in o)*mult(o)
def words(k,M):   # nondecreasing words with sum <= M
    out=[]
    def rec(k,lo,rem,cur):
        if k==0: out.append(tuple(cur)); return
        for x in range(lo,rem+1): rec(k-1,x,rem-x,cur+[x])
    rec(k,0,M,[]); return out
Xc={}
def X(n,M):       # columns a^dag_W Tt_p^dag |0>, p+|W| = M, and the weighted transpose  <X| = X^T diag(norm)
    if (n,M) in Xc: return Xc[n,M]
    B,ix=states(n,M); lab=[(M-sum(W),W) for W in words(n-3,M)]; T=[[0]*len(B) for _ in lab]
    for c,(p,W) in enumerate(lab):
        for o in states(3,p)[0]: T[c][ix[tuple(sorted(o+W))]]+=6//mult(o)*f(p)//math.prod(f(x) for x in o)
    XT=fmpz_mat(T); XN=fmpz_mat([[v*w for v,w in zip(r,[nrm(o) for o in B])] for r in T]); Xc[n,M]=(lab,{l:i for i,l in enumerate(lab)},XT,XN); return Xc[n,M]
Mc={}
def raise_(n,M):  # sum_i z_i : (n,M)->(n,M+1)
    if ('r',n,M) not in Mc:
        B,_=states(n,M);C,ix=states(n,M+1); R=[[0]*len(B) for _ in C]
        for i,o in enumerate(B):
            for m in set(o): l=list(o); l.remove(m); R[ix[tuple(sorted(l+[m+1]))]][i]+=o.count(m)
        Mc['r',n,M]=fmpz_mat(R)
    return Mc['r',n,M]
def lower_(n,M):  # sum_i d/dz_i : (n,M)->(n,M-1)
    if ('l',n,M) not in Mc:
        B,_=states(n,M);C,ix=states(n,M-1); R=[[0]*len(B) for _ in C]
        for i,o in enumerate(B):
            for m in set(o):
                if m: l=list(o); l.remove(m); R[ix[tuple(sorted(l+[m-1]))]][i]+=o.count(m)*m
        Mc['l',n,M]=fmpz_mat(R)
    return Mc['l',n,M]
def xrank(n,M): return X(n,M)[2].rank() if M>=0 else 0
P0=(1<<61)-1
def rel(n,D):     # integer vectors spanning the part of range(H_n) killed by the centre-of-mass lowering operator
    r=xrank(n,D)-xrank(n,D-1)
    if r==0: return None
    lab,_,XT,XN=X(n,D); V=XT.transpose(); den=1; Y=V; tot=[[Fr(0)]*len(lab) for _ in range(V.nrows())]
    acc=fmpq_mat(V); dn=[V]
    for k in range(1,D+1):
        Y=lower_(n,D-k+1)*Y; Z=Y
        if Z.nrows()==0: break
        for l in range(k): Z=raise_(n,D-k+l)*Z
        acc=acc+fmpq_mat(Z)*fmpq((-1)**k,f(k)*n**k)
    num,den=acc.numer_denom(); assert (lower_(n,D)*num).rank()==0 if D else True
    # greedy choice of r independent columns, modulo a prime (independence mod p implies independence over Q)
    ech,rk=nmod_mat(num,P0).rref(); piv=[]; j=0
    for i in range(rk):
        while int(ech[i,j])==0: j+=1
        piv.append(j)
    assert len(piv)<=r
    if len(piv)<r: raise SystemExit('unlucky prime')
    cols=num.transpose().tolist(); C=[]
    for j in piv:
        g=math.gcd(*[int(x) for x in cols[j]]); C.append([int(x)//g for x in cols[j]])
    return fmpz_mat(C).transpose()
# ---- normal ordering of sum_r F_r^dag F_r
def matchings(A,B):   # a_A a^dag_B = sum coef a^dag_{rest B} a_{rest A}
    if not A: return [(1,tuple(B),())]
    out=[]; a=A[-1]; A2=A[:-1]
    for c,x,y in matchings(A2,B): out.append((c,x,tuple(sorted(y+(a,)))))
    for l,b in enumerate(B):
        if a==b:
            for c,x,y in matchings(A2,B[:l]+B[l+1:]): out.append((c*f(a),x,y))
    return out
q=cert['q']; EM=max(o[3] for F in cert['families'] for o in F['ops']); scale=2*q+2*EM; Gh=defaultdict(int); nsq=0
for F in cert['families']:
    ops=[(tuple(I),tuple(J),p,e) for I,J,p,e in F['ops']]
    for I,J,p,e in ops:
        if (len(I),len(J)) not in ((0,0),(1,1),(0,1),(1,2),(1,0),(2,1)) or len(I)-len(J)!=F['charge'] or p+sum(J)-sum(I)!=F['t'] or list(I)!=sorted(I) or list(J)!=sorted(J) or p<0: fail('bad operator')
        if p+sum(J)+sum(I)>(cap[6] if len(I)+len(J)==3 else cap[5]) or len(I)+len(J)>3: fail('operator above the cut-off')
    L=fmpz_mat(F['rows']); G=(L.transpose()*L).tolist(); nsq+=len(F['rows']); mc={}
    for i,(I1,J1,p1,e1) in enumerate(ops):
        Gi=G[i]
        for j in range(i,len(ops)):
            I2,J2,p2,e2=ops[j]; g=int(Gi[j])<<(2*EM-e1-e2)
            if not g: continue
            key=(I1,I2)
            if key not in mc: mc[key]=matchings(I1,I2)
            for c,x,y in mc[key]:
                a=(p1,tuple(sorted(J1+x))); b=(p2,tuple(sorted(J2+y))); v=g*c
                if i==j: Gh[a,b]+=v
                else: Gh[a,b]+=v; Gh[b,a]+=v
eta=Fr(0); by=defaultdict(list)
for (a,b),v in Gh.items():
    n=3+len(a[1]); assert len(b[1])==n-3
    if n==3:
        if a[0]!=b[0]: raise SystemExit('rotation')
        eta+=Fr(v*6*3**a[0]*f(a[0]),1)
    else: by[n,a[0]+sum(a[1])].append((a,b,v))
eta/=2**scale; print(f'A: {nsq} squares, eta = {float(eta):.10f}, normal ordering {time.time()-t0:.0f}s',flush=True)
Ghat={}
for (n,M),l in by.items():
    if M>cap[n]: fail(f'term above cut-off {n,M}')
    ix=X(n,M)[1]; H=[[0]*len(ix) for _ in ix]
    for a,b,v in l: H[ix[a]][ix[b]]+=v
    Ghat[n,M]=fmpz_mat(H)
def Q(m): return fmpq_mat(m)
def wform(n,D,tau):   # |<w_D|psi>|^2 as vector and scalar, w_D = symmetrised normalised (Z3/3 - Z2/2)^D or (Z3/3 - z4)^D
    lab,ix,_,_=X(n,D); v=[Fr(0)]*len(lab)
    for p in range(D+1):
        s=D-p; c=Fr(math.comb(D,p),3**p)*(Fr(-1,2)**s if n==5 else (-1)**s)
        if n==4: v[ix[p,(s,)]]+=c
        else:
            for i in range(s+1): v[ix[p,tuple(sorted((i,s-i)))]]+=c*math.comb(s,i)
    y=fmpq_mat([[fmpq(x.numerator,x.denominator) for x in v]])*Q(tau); s=Fr(1)/(6*f(D)*Fr(4,3)**D) if n==4 else Fr(1)/(12*f(D)*Fr(5,6)**D); return y,fmpq(s.numerator,s.denominator)
def tt(D,tau):       # rows <0|Tt_p Tt_{D-p}|psi>
    lab,ix,_,_=X(6,D); V=[]
    for p in range(D+1):
        r=D-p; v=[0]*len(lab)
        for o in states(3,r)[0]: v[ix[p,o]]+=6//mult(o)*f(r)//math.prod(f(x) for x in o)
        V.append(v)
    return fmpz_mat(V)*tau
def c6form(D,tau):   # w_6 w_6^T of (8.2); must equal C_6 = sum_{p+q=D} |T_p^dag T_q^dag><T_p^dag T_q^dag| (Lemma 4.3), tested here exactly
    Y=tt(D,tau); C=None
    for p in range(D+1):
        y=fmpz_mat([Y.tolist()[p]]); t=fmpq_mat(y.transpose()*y)*fmpq(1,36*3**D*f(p)*f(D-p)); C=t if C is None else C+t
    y=fmpz_mat([[(-1)**(D-p)*math.comb(D,p) for p in range(D+1)]])*Y; W=fmpq_mat(y.transpose()*y)*fmpq(1,36*6**D*f(D))
    if W!=C: fail(f'w6 w6^T differs from C6 at D={D}')
    return W
def ldl(S):
    n=S.nrows(); A=S.tolist(); mn=None
    for k in range(n):
        d=A[k][k]
        if not d>0: return False
        for i in range(k+1,n):
            if A[i][k]==0: continue
            l=A[i][k]/d
            for j in range(k+1,i+1): A[i][j]-=l*A[j][k]
            for j in range(k+1,i+1): A[j][i]=A[i][j]
    return True
fq=lambda x: fmpq(x.numerator,x.denominator); info=[]; relmin=9; Rk={}
al={4:cert['a4'],5:cert['a5'],6:{}}; ep={4:{},5:cert['e5'],6:cert['e6']}
for nn in (4,5,6):
    for s,v in list(al[nn].items())+list(ep[nn].items()):
        if Fr(v)<0 or int(s)>cap[nn]: fail('negative or misplaced allowance')
for n in (4,5,6):
    for D in range(cap[n]+1):
        R=rel(n,D)
        if R is None: continue
        r=R.ncols(); tau=X(n,D)[3]*R; Rk[n,D]=r
        if n==6: S=c6form(D,tau)*fq(1-th)
        else:
            y,s=wform(n,D,tau); c=3*(Fr(-1,3) if n==4 else Fr(-2,3))**D+Fr(al[n].get(str(D),0)); S=y.transpose()*y*(s*fq(c))
        psi=R; Kab=None
        for M in range(D,cap[n]+1):
            k=M-D
            if (n,M) in Ghat:
                tk=X(n,M)[3]*psi; c=Fr(1 if brk else 3,n)/(n**k*f(k))/2**scale; S=S-fmpq_mat(tk.transpose()*Ghat[n,M]*tk)*fq(c)
            if M<cap[n]: psi=raise_(n,M)*psi
        e=Fr(ep[n].get(str(D),0))
        if e:
            tl=tau.tolist(); HR=[[x*fmpq(1,nrm(W)*6*3**p*f(p)) for x in tl[i]] for i,(p,W) in enumerate(X(n,D)[0])]   # H_n on the block
            S=S+tau.transpose()*fmpq_mat(HR)*fq(e/LAMN[n])
        if not ldl(S): fail(f'block {n,D} not positive'); info.append((n,D))
print(f'A: {len(Rk)} blocks, largest {max(Rk.values())}, not positive: {info[:8]}  {time.time()-t0:.0f}s',flush=True)
# ---- (F2) and (F3), ball arithmetic
A_=lambda x: arb(fq(Fr(x))); one=arb(1)
def th_(D): return (-arb(D)).exp()*arb(D)**D/f(D) if D else one
def m(l):            # max_q e^-l l^q/q!  at q = floor(l), l rational
    l=Fr(l); q=l.numerator//l.denominator; return (-A_(l)).exp()*A_(l)**q/f(q)
AB={4:(2,1),5:(6,6),6:(42,54)}
def Pp(n,D): k=n-3; return arb(n)/3*math.comb(D+k-1,k-1)/f(k)/th_(D)
def mubar(n,D,N=4000):   # upper Riemann sum: m is decreasing; weight (k-1)(1-u)^(k-2) integrated exactly on each cell
    if n==4: return m(4*D)
    s_=arb(0)
    for i in range(N):
        a,b=Fr(i,N),Fr(i+1,N); w=b-a if n==5 else (1-a)**2-(1-b)**2; s_+=A_(w)*m(4*D*a)
    return s_
o0=cap[5]+1+(cap[5]%2)      # first odd D > D_4 = D_5
odd=range(o0,202,2)         # beyond: consecutive odd terms decrease by a factor < 1/2, remainder < last term
F2={'eta':A_(eta)}; F3={}
F2['a4']=sum((A_(v)*8/3/th_(int(D)) for D,v in cert['a4'].items()),arb(0)); F3['a4']=sum((A_(v)*4/3*m(4*int(D))/th_(int(D)) for D,v in cert['a4'].items()),arb(0))
F2['a5']=sum((A_(v)*5/3/th_(int(D)) for D,v in cert['a5'].items()),arb(0)); F3['a5']=sum((A_(v)*10/3*m(Fr(5*int(D),2))/th_(int(D)) for D,v in cert['a5'].items()),arb(0))
tH=[(5*(arb(2)/3)**D+8*(arb(1)/3)**D)/th_(D) for D in odd]; t6=[(10*(arb(2)/3)**D*m(Fr(5*D,2))+4*(arb(1)/3)**D*m(4*D))/th_(D) for D in odd]
F2['tail']=sum(tH,arb(0))+tH[-1]; F3['tail']=sum(t6,arb(0))+t6[-1]
for n in (5,6):
    F2[f'del{n}']=sum((AB[n][0]*Pp(n,int(D))*A_(Fr(v)/LAMN[n]) for D,v in ep[n].items()),arb(0)); F3[f'del{n}']=sum((AB[n][1]*mubar(n,int(D))*Pp(n,int(D))*A_(Fr(v)/LAMN[n]) for D,v in ep[n].items()),arb(0))
l2=sum(F2.values(),arb(0)); l3=sum(F3.values(),arb(0)); sh=lambda d: ' '.join(f'{k} {v.str(6,radius=False)}' for k,v in d.items())
print('A: (F2) terms:',sh(F2)); print('A: (F3) terms:',sh(F3))
print('A: prices of eps:',' '.join(f'n={n} D={D}: {(AB[n][0]*Pp(n,int(D))/A_(LAMN[n])).str(7,radius=False)}, mubar {mubar(n,int(D)).str(4,radius=False)}' for n in (5,6) for D,v in ep[n].items() if Fr(v)>1e-9))
if not l2<1: fail('F2 not below 1')
if not l3<A_(th): fail('F3 not below theta')
print('RESULT A','VERIFIED' if ok else 'REFUSED','(F1) blocks',len(Rk),'(F2)',l2.str(12),'(F3)',l3.str(8),'theta',th,'g_* >=',(1-l2).str(8),why[:3],f'time {time.time()-t0:.0f}s',flush=True)
if '--selftest' in sys.argv:   # C4, C5, C6 formulas against H^2 = H + L4 + L5 + L6, exactly
    Dm=int(sys.argv[sys.argv.index('--selftest')+1]); Hc={}
    def H(n,M):   # operator on amplitude vectors
        if (n,M) not in Hc:
            B,_=states(n,M); lab,_,XT,XN=X(n,M); W=[fmpq(1,nrm(l[1])*6*3**l[0]*f(l[0])) if True else 0 for l in lab]
            Hc[n,M]=fmpq_mat(XT.transpose())*fmpq_mat([[W[i]*x for x in r] for i,r in enumerate(XN.tolist())])
        return Hc[n,M]
    def form(n,M,psi,op): W=[nrm(o) for o in states(n,M)[0]]; Y=op*psi; return psi.transpose()*fmpq_mat([[W[i]*x for x in r] for i,r in enumerate(Y.tolist())])
    def ann(n,M,m,psi):
        B,_=states(n,M);C,ix=states(n-1,M-m); R=[[0]*len(B) for _ in C]
        for i,o in enumerate(B):
            if m in o: l=list(o); l.remove(m); R[ix[tuple(l)]][i]=o.count(m)*f(m)
        return fmpq_mat(fmpz_mat(R))*psi if C else None
    Z=lambda n,M:H(n,M)*H(n,M)-H(n,M); good=True
    def L(n,k,M,psi):   # form of L_k(C_k) on n-particle vectors psi
        if n==k:
            S=form(n,M,psi,Z(n,M))
            for j in range(4,n): S=S-L(n,j,M,psi)
            return S
        S=None
        for m in range(M+1):
            x=ann(n,M,m,psi)
            if x is not None: y=L(n-1,k,M-m,x)*fmpq(1,f(m)*(n-k)); S=y if S is None else S+y
        return S
    for n,dm in ((4,cap[4]),(5,Dm),(6,min(Dm,cap[6]))):
        for D in range(dm+1):
            R=rel(n,D)
            if R is None: continue
            tau=X(n,D)[3]*R; T=c6form(D,tau) if n==6 else (lambda ys: ys[0].transpose()*ys[0]*(ys[1]*fq(3*(Fr(-1,3) if n==4 else Fr(-2,3))**D)))(wform(n,D,tau))
            if T!=L(n,n,D,fmpq_mat(R)): good=False; print('SELFTEST mismatch',n,D)
    print('A selftest C4,C5,C6 formulas equal to H^2-H-lifts exactly:',good,f'{time.time()-t0:.0f}s')
