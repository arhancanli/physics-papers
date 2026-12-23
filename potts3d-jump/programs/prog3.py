"""Program 3: checks the certificate for six colours (ball arithmetic of Arb, 128 bits; integers are exact).
usage: prog3.py file [file ...]      exit code 0: verified, 1: refused.   What is checked: inequality (A.2) in Appendix A of the paper, for every interval of w.
In the file and in this program the favoured colour is 0 and the others are 1..q-1."""
import sys, itertools, time
from math import comb
from fractions import Fraction as Fr
import numpy as np
from flint import arb, acb, ctx, fmpq
ctx.prec=128
A=lambda f: arb(fmpq(Fr(f).numerator,Fr(f).denominator)); I7=lambda s: int(Fr(s)*10**7) if (Fr(s)*10**7).denominator==1 else sys.exit('too many decimals')
def green(n,lo=-45,hi=44):   # J(n) = int_0^oo prod e^{-2t} I_{n_i}(2t) dt, t=e^u; tails: e^lo below, 2 (pi/16)^(3/2) e^(-hi/2) above
    def f(u,_):
        t=u.exp(); z=t
        for k in n: z=z*(2*t).bessel_i(k,scaled=True)
        return z
    s=arb(0)
    for k in range(lo,hi): s+=acb.integral(f,k,k+1,rel_tol=arb(2)**-60,abs_tol=arb(2)**-60).real
    r=2*(arb.pi()/16)**(arb(3)/2)*(-arb(hi)/2).exp()+arb(lo).exp(); return s+r/2+arb(0,1)*(r/2)
J0=green((0,0,0)); J1=J0-arb(1)/6; J2=green((1,1,0)); J3=green((1,1,1)); J=[J0,J1,J2,J3,6*J1-J0-4*J2]
def Fpoly(name):              # coefficients on the class averages 1, 100, 110, 111, 200 of cos(k.x)
    k,a=name.split(':'); a=Fr(a)
    if k=='ray': s=[1]*(3-int(a))+[-1]*int(a); assert len(s)==3; return [Fr(1),Fr(sum(s)),Fr(s[0]*s[1]+s[0]*s[2]+s[1]*s[2]),Fr(s[0]*s[1]*s[2]),Fr(0)]
    return {'sq':[1+Fr(3,2)*a*a,6*a,6*a*a,Fr(0),Fr(3,2)*a*a],'diff':[Fr(1),Fr(0),Fr(-2),Fr(0),Fr(1)],'sin':[Fr(1),Fr(0),Fr(0),Fr(0),Fr(-1)],'cc':[Fr(1),Fr(0),Fr(0),Fr(0),Fr(1)]}[k]
def norm(c):
    m={0:0}; return tuple(m.setdefault(a,len(m)) for a in c)
def pats(n,q):
    P=[()]
    for _ in range(n): P=[p+(k,) for p in P for k in range(min(max((0,)+p)+1,q-1)+1)]
    return P
def past_region(q,R2):        # polynomials (in w) of Z on R = {y before 0 in lexicographic order, |y|^2 <= R2} and on R + 0: sum over edge sets w^edges q^clusters
    B=320; S=[y for y in itertools.product(range(-3,4),repeat=3) if y<(0,0,0) and sum(a*a for a in y)<=R2]; nb={y:[z for z in S if sum(abs(a-b) for a,b in zip(y,z))==1] for y in S}; T=[y for y in S if sum(map(abs,y))==1]; assert len(T)==3
    act=[]; st={():1}; done=set(); used=set(); left=set(S)-set(T); peak=0
    def add(y,st):
        act.append(y); return {k+(max(k,default=-1)+1,):v for k,v in st.items()}
    def edge(y,z,st):
        i,j=act.index(y),act.index(z); new=dict(st)
        for k,v in st.items():
            a,b=k[i],k[j]
            if a!=b: m={}; k=tuple(m.setdefault(a if c==b else c,len(m)) for c in k)
            new[k]=new.get(k,0)+(v<<B)
        return new
    def drop(y,st):
        i=act.index(y); act.pop(i); new={}
        for k,v in st.items():
            r=k[:i]+k[i+1:]; v=v if k[i] in r else q*v; m={}; r=tuple(m.setdefault(c,len(m)) for c in r); new[r]=new.get(r,0)+v
        return new
    def ensure(y,st):
        if y not in act: st=add(y,st)
        return st
    while left:
        y=min(left,key=lambda y:(len([z for z in nb[y] if z not in act and z not in done])+(y not in act)+len(act),y)); st=ensure(y,st)
        for z in nb[y]:
            if z in done or frozenset((y,z)) in used: continue
            st=ensure(z,st); st=edge(y,z,st); used.add(frozenset((y,z)))
        peak=max(peak,len(st)); st=drop(y,st); done.add(y); left.discard(y)
    for y in T: st=ensure(y,st)
    assert not any(z in T for y in T for z in nb[y]); Z7=sum(v*q**len(set(k)) for k,v in st.items()); st=add((0,0,0),st)
    for y in T: st=edge(y,(0,0,0),st)
    Z8=sum(v*q**len(set(k)) for k,v in st.items()); cut=lambda Z: [(Z>>(B*i))&((1<<B)-1) for i in range(Z.bit_length()//B+1)]
    ne=sum(map(len,nb.values()))//2; c7,c8=cut(Z7),cut(Z8); assert len(used)==ne and len(c7)==ne+1 and len(c8)==ne+4 and (1<<B)>2**(ne+3)*q**(len(S)+1)
    for c,W in ((c7,S),(c8,S+[(0,0,0)])):     # independent values: all edge sets with at most 4 edges (a cycle needs 4: the unit squares), and the set of all edges
        n,e,has=len(W),len(c)-1,set(W); sq=sum(all((x+a*(i==0)+b*(j==0),y+a*(i==1)+b*(j==1),z+a*(i==2)+b*(j==2)) in has for a in (0,1) for b in (0,1)) for x,y,z in W for i,j in ((0,1),(0,2),(1,2)))
        assert [c[k] for k in range(4)]==[comb(e,k)*q**(n-k) for k in range(4)] and c[4]==comb(e,4)*q**(n-4)+sq*(q**(n-3)-q**(n-4)) and c[-1]==q and min(c)>0
    print('  past region: %d sites, %d edges, %d states'%(len(S),ne,peak),flush=True); return c7,c8
V=list(itertools.product((0,1),repeat=3)); D=[[sum(abs(a-b) for a,b in zip(x,y)) for y in V] for x in V]
SYM=[(pm,fl) for pm in itertools.permutations(range(3)) for fl in V]; G8=[[V.index(tuple(v[pm[k]]^fl[k] for k in range(3))) for v in V] for pm,fl in SYM]
U6=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]; G6=[[U6.index(tuple((-1)**fl[k]*u[pm[k]] for k in range(3))) for u in U6] for pm,fl in SYM]
def certificate(fn):
    T0=time.time(); L=open(fn).read().split('\n'); q=int(L[0].split()[1]); why=set(); lev=Fr(L[0].split()[3]); F=[Fpoly(z) for z in L[1].split()[1:]]; reps=[tuple(map(int,z)) for z in L[2].split()[1:]]
    if lev!=Fr(1,2): why.add('level is not 1/2')
    P=pats(8,q); ix={p:i for i,p in enumerate(P)}; orb=np.full(len(P),-1); im=[]
    for k,r in enumerate(reps):
        I=[ix[norm([r[g[i]] for i in range(8)])] for g in G8]; im.append(I); assert all(orb[i] in (-1,k) for i in I); orb[I]=k
    assert (orb>=0).all(); im=np.array(im); six=pats(6,q); s6={p:i for i,p in enumerate(six)}
    c=lambda *x: V.index(x); pl=[c(0,0,0),c(0,0,1),c(1,1,0),c(1,1,1)]; le=[c(1,0,0),c(1,0,1)]; ri=[c(0,1,0),c(0,1,1)]
    DL=np.array([s6[norm([p[i] for i in pl+le])] for p in P]); DR=np.array([s6[norm([p[i] for i in pl+ri])] for p in P])
    feat=[]                    # per orbit: exact averages
    cls=lambda a,b: min(norm((a,)+z) for z in itertools.permutations(b))
    for r in reps:
        pr=lambda d,f: Fr(sum(f(r[i],r[j]) for i in range(8) for j in range(8) if D[i][j]==d),{1:24,2:24,3:8}[d]); co={}
        for i in range(8): z=cls(r[i],[r[j] for j in range(8) if D[i][j]==1]); co[z]=co.get(z,0)+Fr(1,8)
        feat.append((pr(1,lambda a,b:a==b),[Fr(r.count(0),8)]+[pr(d,lambda a,b:a==b==0) for d in (1,2,3)],pr(1,lambda a,b:(a==0)!=(b==0)),pr(1,lambda a,b:a==b!=0),co))
    head={}; hid=np.array([head.setdefault(p[:7],len(head)) for p in P]); hm=[max(h) for h in head]; mu=[1 if p[7]<=hm[h] else q-1-hm[h] for p,h in zip(P,hid)]; assert min(mu)>0
    rows=[[] for _ in head]; [rows[h].append((m,o)) for h,m,o in zip(hid,mu,orb)]; hi=hid[im]
    sh=sorted({min(norm([s[g[i]] for i in range(6)]) for g in G6) for s in six}); star=[]     # shell orbits
    for s in sh:
        ent=[]; mx=max(s)
        for a in range(min(mx+1,q-1)+1):
            m=1 if a<=mx else q-1-mx; imgs=[[s[g[i]] for i in range(6)] for g in G6]; lr=[(s6[norm((a,)+tuple(z[2:])+(z[0],))],s6[norm((a,)+tuple(z[2:])+(z[1],))]) for z in imgs]; co={}
            for t in itertools.product((0,1),(2,3),(4,5)): z=cls(a,[s[i] for i in t]); co[z]=co.get(z,0)+Fr(1,8)
            ent.append((m,s.count(a),np.array(lr),co))
        star.append((Fr(sum(s[2*i]==s[2*i+1]==0 for i in range(3)),3),ent))
    c7,c8=past_region(q,6); w0=((arb(q)**2/4+6*J0*(q-1)).sqrt()-arb(q)/2); end=0; worst=None; p=3; n=0
    def table(nn):             # exact integers (units 1e-5) n x number of 6-patterns
        nonlocal p; M=np.zeros((nn,len(six)),np.int64)
        for k in range(nn):
            for z in L[p].split(): a,b=z.split(':'); v=Fr(b)*10**5; assert v.denominator==1; j=s6[tuple(map(int,a))]; assert M[k,j]==0; M[k,j]=int(v)
            p+=1
        if nn: assert float((np.abs(M).astype(float)**2).sum(0).max())*50<2**62
        return M
    while p<len(L) and L[p]:
        _,a,b,z=L[p].split(); a,b=I7(a),I7(b); z=Fr(z); x=[Fr(v) for v in L[p+1].split()[1:]]; g={tuple(map(int,e.split(':')[0])):Fr(e.split(':')[1]) for e in L[p+2].split()[1:]}; assert len(x)==len(F) and L[p][0]=='I' and L[p+1][0]=='X' and L[p+2][0]=='K'
        p+=3; assert L[p][0]=='D'; nn=int(L[p].split()[1]); p+=1; DM=table(nn); assert L[p][0]=='S'; nn=int(L[p].split()[1]); p+=1; SM=table(nn); assert L[p][0]=='Y'; y=[A(Fr(v)) for v in L[p].split()[1:]]; p+=1; assert len(y)==len(reps)
        if a!=end or b<=a: why.add('gap between intervals')
        end=b; n+=1
        if min(x)<0: why.add('negative multiplier')
        if a==0 and any(x): why.add('multiplier at w = 0')
        w=A(Fr(a,10**7)); W=1+w; b2=(1+A(Fr(b,10**7))).log(); kd=(DM[:,DL]*DM[:,DR]).sum(0)[im].sum(1)
        xJ=sum((A(xx)*sum((A(f)*j for f,j in zip(ff,J)),arb(0)) for xx,ff in zip(x,F) if xx),arb(0)); xF=[sum(xx*ff[j] for xx,ff in zip(x,F)) for j in range(5)]
        if a: cc=A(q-1)/(w*(w+q)); ka=(1+cc)/W; psi=(cc,1+cc,ka/W,ka)
        ey=[v.exp() for v in y]; N=[sum((m*ey[o] for m,o in r),arb(0)) for r in rows]; LN=[v.log() for v in N]; EU=[]
        for k,(e,G,mix,same,co) in enumerate(feat):
            u=z*(G[0]-Fr(1,2))-sum(v*g[c] for c,v in co.items())-sum(xF[j]*G[j] for j in range(4))+sum(xF)/4+Fr(int(kd[k]),48*10**10); u=A(u)+3*b2*A(e)
            if a: u+=xJ*(psi[0]*A(G[1])+psi[1]*A(mix)+psi[2]*A(same)+psi[3]*A(1-G[1]-mix-same))
            EU.append((u+sum((LN[h] for h in hi[k]),arb(0))/48).exp())
        cube=arb(-10)
        for r,v in zip(rows,N): cube=cube.max((sum((m*EU[o] for m,o in r),arb(0))/v).log())
        WW=W.union(1+A(Fr(b,10**7))); sm=arb(-10) if len(SM) or any(g.values()) or xF[4] else arb(0)
        if not sm.is_zero():
            for P2,ent in star:
                ph=[A(sum(v*g[c] for c,v in co.items())+Fr(int((SM[:,lr[:,0]]*SM[:,lr[:,1]]).sum()),48*10**10)) for m,na,lr,co in ent]; s=ph[0]-A(xF[4]*P2)
                for (m,na,_,_),f in zip(ent[1:],ph[1:]): s+=(f-ph[0])*m/sum((m2*WW**(n2-na) for m2,n2,_,_ in ent),arb(0))
                sm=sm.max(s)
        low=(sum((c*w**i for i,c in enumerate(c8)),arb(0))/sum((c*w**i for i,c in enumerate(c7)),arb(0))).log(); sl=low-cube-sm
        if not sl>0: why.add('inequality fails')
        lo=float(sl.lower()); worst=lo if worst is None else min(worst,lo)
        if n%10==0: print('  %d intervals, w to %.6f, smallest slack %.6f, %.0fs'%(n,b/1e7,worst,time.time()-T0),flush=True)
    if not A(Fr(end,10**7))>w0: why.add('does not reach w0')
    print('RESULT program 3  q = %d  %d intervals  0 <= w <= %.7f  w0 = %s  smallest slack %.7f : %s  %.0fs'%(q,n,end/1e7,w0.str(9,radius=False),worst,'VERIFIED' if not why else 'REFUSED (%s)'%', '.join(sorted(why)),time.time()-T0),flush=True); return not why
if __name__=='__main__':
    ok=True
    for fn in sys.argv[1:]:
        try: ok&=certificate(fn)
        except (AssertionError,KeyError,ValueError,IndexError) as e: print('RESULT program 3 %s : REFUSED (format: %s %s)'%(fn,type(e).__name__,e),flush=True); ok=False
    sys.exit(0 if ok else 1)
