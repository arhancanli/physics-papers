"""Machine enumeration of the events behind the inequalities of Section 9. It uses no list made by hand.
One application of a term V_X of the generator, as in Section 7: every member bond of X is vacuum or in an added family; a family covers any subset of X (also two or
three members) and is even (e), odd (o) or has a history with faces (1). After V_X every member is an atom (a), an atom behind the barrier (x), in the vacuum (v), or in
the vacuum behind the barrier (w). Members in the vacuum are refilled by families of each class; one family may refill several members. Exactly one object is the ANCHOR,
the one that contains the given bond or face: a created bond (new), an added family (hit), a refilling family (fill), or anything through a face at a crossed bond (face).
In the gap step the label plays the role of the added anchor, and the terms that are subtracted that of the refilling anchor. Every event gets a bound by one and the same
rule from the norms of the operators on single atoms. The events are summed for each group of terms of the generator and compared with the named term of bounds.py that has
to contain them.   Usage: python events.py           both points, then the controls: with one named term removed the comparison must fail"""
import sys, os, json, itertools, math, resource, functools
import numpy as np, bounds as B
from bounds import Up
CL=('e','o','1'); BEHIND=('x','w'); LOW=('v','w')
def parts(items):                                                     # all set partitions
    if not items: yield []; return
    h,*t=items
    for p in parts(t):
        yield [[h]]+p
        for i in range(len(p)): yield p[:i]+[[h]+p[i]]+p[i+1:]
def classes(p): return (tuple((tuple(sorted(b)),c) for b,c in zip(p,cs)) for cs in itertools.product(CL,repeat=len(p)))
def enumerate_events(ops,vac0):
    """(added families, outcome, refilling families, anchor); a family is (members, class)"""
    R=range(len(ops))
    for mask in itertools.product((0,1),repeat=len(ops)):
        for p in parts([i for i in R if mask[i]]):
            for bl in classes(p):
                for out in itertools.product(*[('a','x','v','w') if mask[i] else ('a','v') if vac0[ops[i]] else ('a',) for i in R]):
                    low=[i for i in R if out[i] in LOW]
                    for r in range(len(low)+1):
                        for sub in itertools.combinations(low,r):
                            for rp in parts(list(sub)):
                                for rf in classes(rp):
                                    yield from ((bl,out,rf,('new',i)) for i in R if not mask[i] and out[i]=='a')
                                    yield from ((bl,out,rf,('hit',i)) for i in range(len(bl)))
                                    yield from ((bl,out,rf,('fill',i)) for i in range(len(rf)))
                                    yield from ((bl,out,rf,('face',i)) for i in R if out[i] in BEHIND)
def lattice(L):                                                       # the multiplicities, counted on the torus
    V=list(itertools.product(range(L),repeat=3)); sh=lambda x,j,s=1:tuple((x[i]+s*(i==j))%L for i in range(3)); ends={(x,j):(x,sh(x,j)) for x in V for j in range(3)}
    at={x:[b for b in ends if x in ends[b]] for x in V}; faces=[((x,i),(sh(x,i),j),(sh(x,j),i),(x,j)) for x in V for i in range(3) for j in range(i)]; res=set()
    for b in ends:
        x,y=ends[b]; f=[p for p in faces if b in p]; fp=[c for p in f for c in p if c!=b]; cx=[c for c in at[x] if c!=b]; cy=[c for c in at[y] if c!=b]; assert not set(cx)&set(cy)
        outer=sum(len([d for d in at[ends[m][0] if z==ends[m][1] else ends[m][1]] if d!=m]) for z in (x,y) for m in at[z] if m!=b); res.add((len(f),len(fp),len(set(fp)),len(cx)+len(cy),len(cx)*len(cy),outer))
    return res
@functools.lru_cache(None)
def structures(n): return {(tuple(m for m,_ in bl),out,tuple(m for m,_ in rf)) for bl,out,rf,_ in enumerate_events(('C',)*n,{'C':True}) if not set(out)&set(BEHIND) and all(k=='e' for _,k in bl+rf)}
def algebra(nX,J,seed):
    """the set of events against the operators themselves: nX members of X and one more bond, levels 0,1,2, random families on all sets and random operators on the
    members of X. e^{-S} V e^{S} on a label with the excited set J (matrices) = sum over the events of enumerate_events with their signs. Returns the largest difference."""
    rg=np.random.default_rng(seed); n=nX+1; lev=3; D=lev**n; idx=list(itertools.product(range(lev),repeat=n)); pos={x:i for i,x in enumerate(idx)}; subs=[I for k in range(1,n+1) for I in itertools.combinations(range(n),k)]
    fam={I:{a:rg.normal() for a in itertools.product(range(1,lev),repeat=len(I))} for I in subs}; op=[rg.normal(size=(lev,lev)) for _ in range(nX)]; M=np.zeros((D,D))
    for x in idx:
        for I,f in fam.items():
            if all(x[i]==0 for i in I):
                for a,c in f.items():
                    y=list(x)
                    for i,l in zip(I,a): y[i]=l
                    M[pos[tuple(y)],pos[x]]+=c
    V=np.eye(1)
    for i in range(n): V=np.kron(V,op[i] if i<nX else np.eye(lev))
    ex=lambda s:sum(np.linalg.matrix_power(s*M,k)/math.factorial(k) for k in range(n+1)); phi=tuple(1 if i in J else 0 for i in range(n)); v=np.zeros(D); v[pos[phi]]=1; exact=ex(-1)@V@ex(1)@v
    got=np.zeros(D); choose=lambda m,free:[I for I in subs if tuple(i for i in I if i<nX)==m and all(i in free for i in I)]
    def place(y,sets,free,sign):                                       # all ways to put disjoint families that meet X in the given sets
        if not sets: yield y,free,1.; return
        for I in choose(sets[0],free):
            for a,c in fam[I].items():
                z=list(y)
                for i,l in zip(I,a): z[i]=l
                for w,fr,d in place(z,sets[1:],[j for j in free if j not in I],sign): yield w,fr,sign*c*d
    JX=tuple(i for i in J if i<nX)                                    # the members of X that are excited in the label play the role of one added family
    for bl,out,rf in structures(nX):
        if JX and JX not in bl: continue
        for y,_,c in place(list(phi),[b for b in bl if b!=JX],[i for i in range(n) if i not in J],1):
            for o in itertools.product(*[(0,) if q=='v' else range(1,lev) for q in out]):
                am=c*math.prod(op[i][o[i],y[i]] for i in range(nX)); z=list(o)+y[nX:]
                for w,_,d in place(z,list(rf),[i for i in range(n) if z[i]==0],-1): got[pos[tuple(w)]]+=am*d
    if not JX: got[pos[phi]]=exact[pos[phi]]                         # X stays in the vacuum and no family takes part: the energy, not an event
    return float(np.max(abs(got-exact)))
class Table:
    def __init__(s,point,cert,nR=150,nP=40):
        s.pt=pt=B.POINTS[point]; a=(pt['lam'],pt['om']); s.nh=B.Norm(*a,pt['G2'],nR=nR,nP=nP,sig=pt['sig'],u0=pt['u0']); s.nm=nm=B.Norm(*a,pt['G'],nR=nR,nP=nP); s.s2,s.s1=cert
        for f in ('top','lead','n'): setattr(s,f,functools.lru_cache(None)(getattr(s,f)))
        p=s.named(None); U0,Uo,U1,Uf=s.s1; s.Ue=U0-Uo; s.U=U0+U1; s.UC={'e':U0-Uo,'o':Uo,'1':U1}; s.mu={'e':s.Ue/2,'o':Uo,'1':U1}; s.w0=1+sum(s.mu.values()); s.Uf=Uf
        mf=Uf/(4*p['e0']); wf=1.05; s.chi=(wf+mf+mf/wf*(1+mf))**4      # a face at a crossed bond: new | in a family: stays | falls | falls and is refilled
        s.EN=np.arange(1,nm.K0+1.); s.EC=nm.En; s.rel=p['rel'].v; s.Uh=s.s2[0]; al=p['al'].v; W=nm.W; F=s.F={}; s.V0={}; one,zero=Up(1.),Up(0.)
        for o in B.OPS:
            T,Z=nm.number(o); c=.1 if o=='V4' else 0.; N=lambda w,x:[z.v for z in nm.coherent(o,w,x)]                          # V4: the constant that removes <0|V4|0>
            at,K=N(zero,one); cr=np.maximum(N(zero,Up(2.))[0]-at,0); full,Kw=N(one,one); va=np.maximum(full-at,0); vw=np.maximum(N(one,Up(2.))[0]-full-cr,0); z0=Z[0] if o=='C' else 0.
            s.V0[o]=(T[0]*(1+1e-9)+(1e-12 if T[0]==0 else 0),z0); lk=nm.leak.v/W if o=='V1' else 0; n0=0*T[1:]
            F[o]={'a':(T[1:]+c,np.maximum(at-cr,0)+al*T[0]/W+c),'x':(n0,cr*s.chi),'v':(Z[1:],np.maximum(va-vw,0)+al*Z[0]/W+lk),'w':(n0,vw*s.chi),'X':(n0,K*s.chi),'W':(n0,np.maximum(Kw-K,0)*s.chi)}
        q=float(p['q']); c,c2,c4=[float(p[x]) for x in ('c','c2','c4')]; s.kpi=p['kpi'].v
        s.TERMS=[('one',(o,),x,0) for o,x in (('V1',1.),('V2',q),('V3',c),('V4',c4))]+[('X.X',('X','X'),3*q,0),('S.Y',('S','Y'),5*c,0),('R.Y',('R','Y'),5*c2,1),('Y.YC',('YC','Y'),10*c4,0),('C.Y.Y',('C','Y','Y'),25*c4,0)]
    def named(s,g):
        pr={}; B.system(s.nm,s.pt,*s.s1,hi=(s.s2[0],s.nh),only=g,probe=pr); return pr
    def sup(s,f,k='u'):                                               # sup f/En times the bound of the class k (u: without it); an even family has at least the energy 2
        return s.UC.get(k,1.)*max(float(np.max(f[0]/(np.maximum(s.EN,2) if k=='e' else s.EN))),float(np.max(f[1]/s.EC)))
    def r(s,f): return s.sup((f[0]**2,f[1]**2))**.5
    def mix(s,o,l): return [sum(c*s.F[o][q][i] for q,c in l) for i in (0,1)]
    def top(s,o,q):                                                   # sup over all atoms; used for C and for parts in the vacuum (Y grows beyond the net)
        return math.inf if o!='C' and q in ('a','x') else max(float(np.max(s.F[o][q][0])),float(np.max(s.F[o][q][1])))
    def second(s,o,q,E): return s.Uh*float(np.max(s.F[o][{'x':'X','w':'W'}[q]][1]*s.rel/E))
    def lead(s,k,o,q,nu):                                             # crossing at the leading bond: second norm for S_0 (e and o together, counted under e)
        return s.second(o,q,s.EC**nu) if k=='e' else 0. if k=='o' else s.UC['1']*float(np.max(s.F[o][q][1]/s.EC**nu))
    def collapse(s,k,O,T,ld,h=.5):
        """sum over outcomes T={outcome: coefficient} of a family of class k (not the anchor) through the members with operators O; ld: place of the leading crossed bond; h=1/2: a b <= (a^2+b^2)/2 for two given members; h=1: both summed over the members, for an anchor"""
        if len(O)==1:
            return sum(c*s.lead(k,O[0],q[0],1) for q,c in T.items()) if ld==0 else s.sup(s.mix(O[0],[(q[0],c) for q,c in T.items()]),k)
        if len(O)==3:                                                  # C in the middle: bounded
            wt=lambda q:math.prod(s.w0 if z in LOW else 1. for z in q); tot=0.
            for q0 in {q[0] for q in T}:
                D={q[1:]:c for q,c in T.items() if q[0]==q0}; w=max(c/wt(q) for q,c in D.items())
                if ld!=0: tot+=s.top('C',q0)*s.collapse(k,O[1:],D,None if ld is None else ld-1,h); continue
                t=[w*h*s.lead(k,'C',q0,0)*s.r(s.n('Y'))**2]
                for i in (1,0):                                        # one outer bond falls: its part in the vacuum is bounded
                    if all(q[1-i] in LOW for q in D): t.append(sum(s.top('Y',p)*h*s.lead(k,'C',q0,.5)*s.r(s.mix('Y',[(q[i],c) for q,c in D.items() if q[1-i]==p])) for p in {q[1-i] for q in D}))
                tot+=min(t)
            if ld!=0:                                                  # all outcomes of C together
                R={}
                for q,c in T.items(): R[q[1:]]=max(R.get(q[1:],0.),c/wt(q[:1]))
                tot=min(tot,max(float(np.max(z)) for z in s.n('C'))*s.collapse(k,O[1:],R,None if ld is None else ld-1,h))
            return tot
        if ld==1: return s.collapse(k,O[::-1],{q[::-1]:c for q,c in T.items()},0,h)
        a,b=O; G={p:s.mix(b,[(q[1],c) for q,c in T.items() if q[0]==p]) for p in {q[0] for q in T}}
        if ld==0: return sum(min(h*s.lead(k,a,p,.5)*s.r(g),s.top(a,p)*s.sup(g,k) if a=='C' else s.lead(k,a,p,1)*max(float(np.max(z)) for z in g) if b=='C' else math.inf) for p,g in G.items())
        U=s.UC[k]; w=max(c/math.prod(s.w0 if z in LOW else 1. for z in q) for q,c in T.items()); na,nb=s.n(a),s.n(b)
        G2={p:s.mix(a,[(q[0],c) for q,c in T.items() if q[1]==p]) for p in {q[1] for q in T}}
        t=[h*U*s.r(na)*s.r(nb)*w,sum(h*U*s.r(s.F[a][p])*s.r(g) for p,g in G.items()),sum(h*U*s.r(s.F[b][p])*s.r(g) for p,g in G2.items()),sum((s.top(a,p)*s.sup(g,k) if s.top(a,p) else 0.) for p,g in G.items())]
        if b=='C': t.append(max(float(np.max(z)) for z in nb)*w*s.sup(na,k))
        return min(t)
    def run(s):
        """collect: {(name, group): {structure: {outcomes: coefficient}}}; then one number (or the array of the anchor) per name and group"""
        vac0={o:s.V0[o][1]>0 for o in B.OPS}; Q={}; s.lab={}; s.count=0
        for g,ops,x,odd in s.TERMS+[('v.X',('X',),s.kpi*s.Uf,0)]:      # v.X: the last term of (faces), the face in a family without b
            for bl,out,rf,(an,i) in enumerate_events(ops,vac0):
                A=bl[i] if an=='hit' else rf[i] if an=='fill' else None
                if A and A[1]!='e': continue                         # the class of the anchor is a common factor; e stands for S_0
                s.count+=1; oth=tuple(b for b in bl if not(an=='hit' and b is A)); ofi=[b for b in rf if not(an=='fill' and b is A)]; cross=any(q in BEHIND for q in out); cls=[k for _,k in oth]+[k for _,k in ofi]+(['1'] if g=='v.X' else []); par=(odd+sum(k=='o' for k in cls))%2; c=x
                for j in range(len(ops)):
                    if not any(j in m for m,_ in bl): c*=s.V0[ops[j]][out[j]=='v']
                if any(len(m)>1 for m,_ in rf): c=0.                     # a family that refills several members is already in the sum of the families through its first member
                for _,k in ofi: c*=s.mu[k]
                if c==0: continue
                fix=i if an in ('new','face') else A[0][0] if an=='fill' else None
                mark='cross' if cross else 'mark' if '1' in cls else 'plain'
                if an=='new': names=['U1.new.'+mark] if mark!='plain' else ['U0.new']+(['Uo.new.R' if odd else 'Uo.new.mark'] if par else [])
                elif an=='face': names=['CR']
                else:
                    names=['k' if an=='hit' else 'r']
                    if mark=='plain' and par: names.append('Uo.%s.%s'%(an,'R' if odd else 'mark'))
                    if mark=='mark': names.append('U1.%s.mark'%an)
                    if mark=='cross': names.append('U1.fill.behind' if an=='fill' and out[fix]=='w' else 'U1.%s.cross'%an)
                ty='+'.join(''.join(ops[j] for j in b[0])+('*' if an=='hit' and b is A else '') for b in bl) or 'vac'
                for n in names:
                    ld=None if n in ('k','r') or not cross else fix if an=='face' or n=='U1.fill.behind' else next(j for j in range(len(ops)) if out[j] in BEHIND); t=s.lab.setdefault((n,g),{}).setdefault((ty,an),[0,0.]); t[0]+=1
                    K=(ops,oth,A[0] if an=='hit' else None,fix,ld); D=Q.setdefault((n,g),{}).setdefault(K,{}); o=tuple(tuple(out[j] for j in m) for m,_ in oth)+((tuple(out[j] for j in A[0]),) if an=='hit' else ()); D[o]=D.get(o,0.)+c
        S=s.S={}; H=s.H={}; s.part={}
        for (n,g),d in Q.items():
            for (ops,oth,am,fix,ld),T in d.items():
                for p in range(len(oth)-1,-1,-1):                     # integrate one family after the other
                    m,k=oth[p]; R={}
                    for o,c in T.items(): D=R.setdefault(o[:p]+o[p+1:],{}); D[o[p]]=D.get(o[p],0.)+c
                    T={o:s.collapse(k,[ops[j] for j in m],D,m.index(ld) if ld in m else None) for o,D in R.items()}
                if am is None: v=sum(T.values()); S[n,g]=S.get((n,g),0.)+v; kk=(n,g,'+'.join(''.join(ops[j] for j in m) for m,_ in oth)+('|%s'%ops[fix] if fix is not None else '')); s.part[kk]=s.part.get(kk,0.)+v
                else:
                    D=H.setdefault((n,g),{}).setdefault((ops,am,ld in am if ld is not None else False),{})
                    for o,c in T.items(): D[o[0]]=D.get(o[0],0.)+c
        g='v.X'                                                       # the same, b and the face in one family
        for q in LOW:
            for n in ('r','U1.fill.mark' if q=='v' else 'U1.fill.behind'): S[n,g]=S.get((n,g),0.)+s.kpi*s.Uf*s.top('X',q)
        for q in BEHIND: S['CR',g]=S.get(('CR',g),0.)+2/float(s.pt['om'])*s.UC['1']*float(np.max(s.F['X'][q][1]/s.EC**.5))*(s.w0 if q=='w' else 1)
        return s
    def n(s,o): return [sum(s.F[o][q][i]*(s.w0 if q in LOW else 1) for q in 'axvw') for i in (0,1)]
    def arrays(s,key,single=False):
        """pointwise bound of the added anchors without the leading crossing: for every role the largest over the sets of members in the anchor; then the sum over the roles"""
        R={}; tot=[0*s.EN,0*s.EC]
        for (ops,m,ld),D in s.H.get(key,{}).items():
            if ld or (single and len(m)>1): continue
            if len(m)==1: R.setdefault((ops,m[0]),{}).setdefault(m,[]).append(s.mix(ops[m[0]],[(o[0],c) for o,c in D.items()])); continue
            ka=max(c/math.prod(s.w0 if q in LOW else 1. for q in o) for o,c in D.items()); y=[j for j in m if not(len(ops)==3 and j==0)]      # sum of events <= ka * product of the n_O
            if len(y)<len(m): ka*=max(float(np.max(z)) for z in s.n('C'))
            for j in y: R.setdefault((ops,j),{}).setdefault(m,[]).append([ka*z*(z*.5 if len(y)==2 else 1) for z in s.n(ops[j])])
        for l in R.values(): tot=[t+np.max([sum(f[i] for f in v) for v in l.values()],axis=0) for i,t in enumerate(tot)]
        return tot
    def scalars(s,key,cross):                                         # all members summed: marked families next to an anchor with two or three members; or the leading crossing in the anchor
        t=0.
        for (ops,m,ld),D in s.H.get(key,{}).items():
            if cross!=ld or (not cross and len(m)==1): continue
            O=[ops[j] for j in m]
            if not cross: U=s.UC; s.UC={**U,'u':1.}; t+=s.collapse('u',O,D,None,1.); s.UC=U; continue
            for l in range(len(m)):
                T={o:c for o,c in D.items() if next(i for i,q in enumerate(o) if q in BEHIND)==l}
                if T: t+=s.collapse('e',O,T,l,1.)+s.collapse('1',O,T,l,1.)
        return t
    def site(s,p):
        """the six new terms at the vertex of spin M/2-1, M >= 9000: R_b, S_b, Y_bS_b and five Y_cS_b"""
        c,c2=float(p['c']),float(p['c2']); m=c/9000; k=s.nm.k0; P={o:s.V0[o][0]+s.V0[o][1]*s.w0+sum(s.collapse(j,[o],{(q,):(s.w0 if q in LOW else 1.) for q in 'axvw'},None) for j in CL) for o in ('R','S','Y','V3')}
        one=sum(s.collapse(j,['S','Y'],{(a,b):math.prod(s.w0 if q in LOW else 1. for q in (a,b)) for a in 'axvw' for b in 'axvw'},None) for j in CL); n={o:s.n(o) for o in P}
        mine=c*k*P['R']+c2*k*P['S']+m*(P['V3']+1)+5*m*(P['S']*P['Y']+one); f=[c*k*n['R'][i]+c2*k*n['S'][i]+m*(n['V3'][i]+1)+5*m*np.maximum(n['S'][i]*P['Y'],.5*n['S'][i]**2)+2*m*np.maximum(n['Y'][i]*P['S'],.5*n['Y'][i]**2) for i in (0,1)]
        return mine,p['lab'].v,f,[p['ex'][0].v,p['ex'][1].v]
    def compare(s,drop=None):
        """rows (named term, group, events, enumerated, in the program); drop=(name, group): this named term is taken out of the table"""
        rows=[]; val=lambda x:x.v if isinstance(x,Up) else float(x)
        for g in ('one','X.X','S.Y','R.Y','Y.YC','C.Y.Y','v.X'):
            p=s.named(g); n,P,n0,Zt,U,jt=p['n'],p['P'],p['n0'],p['Zt'],p['U'],p['jt']; od=p['OD']; x=lambda t:float(p['total'](t).v); ar=lambda l:[sum(z) if len(z) else 0. for z in zip(*l)]; H=.5; s0=lambda nme:s.S.get((nme,g),0.)
            def row(name,mine,prog,arr=False):
                if (name,g)==drop: prog=[0*z for z in prog] if arr else 0.
                ev=sum(t[0] for k,t in s.lab.get((name,g),{}).items()) if not name.startswith('M') else sum(t[0] for a in ('new','hit','fill') for t in s.lab.get((('Uo' if name=='M(Uo)' else 'U1')+'.%s.mark'%a,g),{}).values())
                if arr: q=max(float(np.max(a/np.maximum(b,1e-300))) for a,b in zip(mine,prog)); rows.append((name,g,ev,s.sup(mine),s.sup([z+0*e for z,e in zip(prog,(s.EN,s.EC))]),q))
                elif mine or prog: rows.append((name,g,ev,mine,prog,mine/max(prog,1e-300)))
            vec=lambda f:[f[0].v,f[1].v]
            if g=='v.X':
                row('U1.new.mark',s0('U1.new.mark'),val(p['kpi']*p['Uf']*n0['X'])); row('k',s.arrays(('k',g)),vec(p['fk']),True); row('U1.hit.mark',s.arrays(('U1.hit.mark',g)),vec(p['fk']),True); row('U1.fill.mark',s0('U1.fill.mark'),0. if drop=='refilled next to a face' else val(p['rf']))
                f1=s.chi**.25; mf=s.Uf/(4*p['e0']); assert max(1.05,(1+mf)/1.05)<=f1            # the face of the anchor at a crossed bond is at most the factor of any face, so CR bounds these events too
                row('face pays eta',4*s.kpi*(s.V0['X'][0]+sum(s.collapse(k,['X'],{(q,):(s.w0 if q in LOW else 1.) for q in 'axvw'},None) for k in CL)),4*float(s.pt['eta'] if '/' not in s.pt['eta'] else eval(s.pt['eta'])))
                site=s.site(p); row('orbital site',*site[:2]); row('orbital bond',site[2],site[3],True)
            else:
                row('U0.new',s0('U0.new'),val(p['B'])); row('k',s.arrays(('k',g)),vec(p['k']),True)
                for nme,Um in (('M(Uo)',p['Uo']),('M(U1)',p['U1'])):
                    a=nme[2:4]; row(nme,s0(a+'.new.mark')+s.U*(s.sup(s.arrays((a+'.hit.mark',g),True))+s.scalars((a+'.hit.mark',g),False)+s0(a+'.fill.mark')),val(p['marked'](Um)))
                if od:
                    row('Uo.new.R',s0('Uo.new.R'),x([c*n0[a]*P[b] for c,a,b in od])); row('Uo.hit.R',s.arrays(('Uo.hit.R',g)),ar([[np.maximum(n[a][i].v*P[b].v,H*n[a][i].v**2)*float(c) for i in (0,1)] for c,a,b in od]),True)
                    row('Uo.fill.R',s0('Uo.fill.R'),x([c*(Zt[a]*P[b]+p['H']*U*jt(a,b)) for c,a,b in od]))
                row('U1.new.cross',s0('U1.new.cross'),val(p['b1'])); row('U1.fill.cross',s0('U1.fill.cross'),val(p['v1']))
                if s.H.get(('U1.hit.cross',g)): row('U1.hit.cross',s.arrays(('U1.hit.cross',g)),vec(p['k1']),True)
            if '.' in g and g not in ('v.X','C.Y.Y'):
                sz,Zm={o:val(v) for o,v in p['sz'].items()},lambda o,Um:val(p['Phi'](p['z'][o],Um)); ops,x0=next((o,c) for h,o,c,_ in s.TERMS if h==g)
                for a,b in (ops,ops[::-1])[:1 if ops[0]==ops[1] else 2]:
                    x1=x0*(2 if a==b else 1); q_=lambda n_,st:sum(v for k_,v in s.part.items() if k_[:2]==(n_,g) and k_[2] in st); ind=(a+'|'+a,a+'+'+b+'|'+a,b+'+'+a+'|'+a); one_=(a+b+'|'+a,b+a+'|'+a); u=val(U); j_=val(jt(a,b)); oo=sz[a]*sz[b]
                    row('r, %s in |0>, two families'%a,q_('r',ind),x1*val(Zt[a]*P[b])); row('r, %s in |0>, one family'%a,q_('r',one_),x1*.5*u*j_)
                    for nme,Um in (('Uo',p['Uo']),('U1',p['U1'])):
                        f=nme+'.fill.mark'; um=val(Um); Pm=val(p['Phi'](n[b],Um)+Um*Zt[b]); row(f+', %s, two families'%a,q_(f,ind),x1*(Zm(a,Um)*val(P[b])+val(Zt[a])*Pm)); row(f+', %s, one family, without w_0'%a,q_(f,one_),x1*.5*um*(j_/s.w0+(0 if drop=='both bonds of one family' else u*oo/s.w0**2)))
            row('r',s0('r'),val(p['VR'])); row('U1.fill.behind',s0('U1.fill.behind'),val(p['CR'])); row('CR',s0('CR'),val(p['CR'])); row('CRs',s.scalars(('U1.hit.cross',g),True),val(p['CRs']))
        return rows
if __name__=='__main__':
    ce=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificate_bounds.json')))
    for L in (3,4): print('torus L=%d: faces at a bond, partners on them (with and without repetition), partners at the ends, middle and outer places in triples'%L,lattice(L))
    w=max(algebra(nX,J,7*nX+len(J)) for nX in (1,2,3) for J in ((),(0,),(0,nX),(nX,),tuple(range(nX)))); print('events against matrices, 15 cases: largest difference %.1e'%w,'agree' if w<1e-9 else 'DIFFERENT (WRONG)')
    for pt in ('I','II'):
        t=Table(pt,ce[pt]).run(); rows=t.compare(); bad=[r for r in rows if r[5]>1+1e-9]; print(pt,'events',t.count,'comparisons',len(rows),'not covered',len(bad),'ALL COVERED' if not bad else 'NOT COVERED')
        for r in rows: print('   %-34s %-6s events %6d  enumerated %.4e  program %.4e  ratio %.4f%s'%(r+('   <== NOT COVERED' if r in bad else '',)))
        for d in ('both bonds of one family','refilled next to a face',('U1.new.cross','S.Y'),('CRs','C.Y.Y')):
            b=[r[:2] for r in t.compare(d) if r[5]>1+1e-9]; print('  CONTROL without the term',d,'reported, as it must be:' if len(b)>len(bad) else 'NOT REPORTED (WRONG)',*['%s (%s)'%x for x in b][:4])
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
