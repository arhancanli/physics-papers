"""Remark 7.10: the uniform gap of the honeycomb model for small |J_x|+|J_y| from its exact solution. Shares no code with the other programs.
Fermions: in a sector with signs u the levels are -sum(s)+2*(sum of a subset of s), s = singular values of M = Jz+Jx*ux*S1+Jy*uy*S2.
 A  2x3 torus, 12 spins: in each of the 128 sectors of the six W_p and the two loops the 32 spin levels are one parity half of the fermion levels.
 B  8x8 torus: -tr|M| = -Jz*sum_k binom(1/2,k) tr X^k, X=T+T*+T*T; all entries positive in the majorant, row sum 2t+t^2, t=(|Jx|+|Jy|)/|Jz|.
 C  8x8 torus: walks that do not wind = average over twists of the two boundary conditions. Cost for each flux / (Jx^2Jy^2/8Jz^3) = 1+O(t^2).
 D  walks that wind: size against L.   E  smallest singular value >= Jz-|Jx|-|Jy|.
 F  the lowest pair of fluxes among the spin states. Which vacua are spin states: no singular value vanishes for t<1, so it is decided at Jx=Jy=0.
    There all sigma^z sigma^z = 1, and W_p and the loops are Pauli strings of the pseudospins; a sector occurs iff its signs respect all their relations.
    Part A compares this rule with the spin levels.
Wrong variants that must be refused: W_p with the opposite sign (A); cost 1/16 or 1/4 for each flux (C); winding walks ignored on the 5x5 torus (F)."""
import itertools, sys
import numpy as np
bad=0
def say(ok,t):
    global bad; bad+=not ok; print(("PASS " if ok else "FAIL ")+t,flush=True)
class Torus:
    def __init__(s,A,B):
        s.A,s.B,s.N=A,B,A*B; s.cell=[(i,j) for i in range(A) for j in range(B)]; s.ix={c:k for k,c in enumerate(s.cell)}
        s.r=[s.at(i+1,j) for i,j in s.cell]; s.up=[s.at(i,j+1) for i,j in s.cell]; N=s.N
        # unknown bits: ux(0..N-1), uy(N..2N-1); one equation for each hexagon, two for the loops
        E=np.zeros((N+2,2*N),int)
        for k in range(N):
            for b in (k,N+s.r[k],s.up[k],N+k): E[k,b]^=1
        for i in range(A): E[N,s.at(i,0)]=1
        for j in range(B): E[N+1,N+s.at(0,j)]=1
        s.E=E; M=np.c_[E,np.eye(N+2,dtype=int)]; s.piv=[]; row=0
        for c in range(2*N):
            p=[q for q in range(row,N+2) if M[q,c]]
            if not p: continue
            M[[row,p[0]]]=M[[p[0],row]]
            for q in range(N+2):
                if q!=row and M[q,c]: M[q]^=M[row]
            s.piv.append(c); row+=1
        s.T=M[:,2*N:]
    def at(s,i,j): return s.ix[(i%s.A,j%s.B)]
    def signs(s,flux,eta):
        b=np.r_[flux,[(1-e)//2 for e in eta]].astype(int); x=np.zeros(2*s.N,int); x[s.piv]=(s.T@b%2)[:len(s.piv)]
        assert ((s.E@x-b)%2==0).all(); return 1-2*x[:s.N],1-2*x[s.N:]
    def M(s,flux,eta,J,tw=(1,1)):
        ux,uy=s.signs(flux,eta); m=np.zeros((s.N,s.N),complex)
        for k,(i,j) in enumerate(s.cell):
            m[k,k]+=J[2]; m[k,s.r[k]]+=J[0]*ux[k]*(tw[0] if i==s.A-1 else 1); m[k,s.up[k]]+=J[1]*uy[k]*(tw[1] if j==s.B-1 else 1)
        return m if tw!=(1,1) else m.real
    def sv(s,*a): return np.linalg.svd(s.M(*a),compute_uv=False)
    def relations(s):
        def mul(a,b): return (a[0]^b[0],a[1]^b[1],a[2]*b[2]*(-1)**bin(a[1]&b[0]).count("1"))       # c X^x Z^z
        X=lambda k:(1<<k,0,1); Z=lambda k:(0,1<<k,1); Y=lambda k:(1<<k,1<<k,1j); ops=[]
        def prod(l):
            r=(0,0,1)
            for o in l: r=mul(r,o)
            return r
        for k in range(s.N): ops.append(prod([Z(k),Y(s.r[k]),Y(s.up[k]),Z(s.up[s.r[k]])]))
        a=prod([X(s.at(i,0)) for i in range(s.A)]); ops.append((a[0],a[1],a[2]*(-1)**(s.A-1)))      # row loop: links x,z,x,z,..., the z-links moved to the right
        a=prod([X(s.at(0,j)) for j in range(s.B)]); ops.append((a[0],a[1],-a[2]))                   # column loop: the same, and sigma^y sigma^y = -X
        piv={}; s.rel=[]
        for k,o in enumerate(ops):
            v,t=o[0]|o[1]<<s.N,1<<k
            while v and v.bit_length() in piv: q=piv[v.bit_length()]; v^=q[0]; t^=q[1]
            if v: piv[v.bit_length()]=(v,t)
            else: S=[j for j in range(s.N+2) if t>>j&1]; s.rel.append((S,prod([ops[j] for j in S])[2].real))
        return s
    def physical(s,flux,eta):
        v=[1-2*x for x in flux]+list(eta); return all(np.prod([v[k] for k in S])==c for S,c in s.rel)
    def lowest(s,flux,J):         # lowest spin state for the given fluxes
        out=[]
        for h in itertools.product((1,-1),repeat=2): e=s.sv(flux,h,J); out.append(-e.sum()+(0 if s.physical(flux,h) else 2*e.min()))
        return min(out)
    def nowind(s,flux,J,n=4):
        ph=[np.exp(2j*np.pi*(k+.5)/n) for k in range(n)]      # shifted grid; keeps windings that are multiples of n only (length >= n*L)
        return -np.mean([s.sv(flux,(1,1),J,(a,b)).sum() for a in ph for b in ph])
def partA(J=(.21,-.17,1.)):
    T=Torus(2,3); n=12; d=1<<n; idx=np.arange(d); Id=(0,0,1)
    def mul(a,b): return (a[0]^b[0],a[1]^b[1],a[2]*b[2]*(-1)**bin(a[1]&b[0]).count("1"))     # c X^x Z^z
    def P(q,l): return {"x":(1<<q,0,1),"z":(0,1<<q,1),"y":(1<<q,1<<q,1j)}[l]                  # Y=iXZ
    def link(k,l): t={"x":T.r[k],"y":T.up[k],"z":k}[l]; return mul(P(2*k,l),P(2*t+1,l))
    par=np.array([bin(k).count("1")&1 for k in range(d)])
    def act(o,v): w=np.empty_like(v); w[idx^o[0]]=(o[2]*(1-2*par[idx&o[1]]))[:,None]*v; return w
    H=[(-J["xyz".index(l)],link(k,l)) for k in range(6) for l in "xyz"]
    W=[]
    for k in range(6):          # the six spins of (7.13)
        a,b,c=T.r[k],T.up[k],T.up[T.r[k]]; o=Id
        for f in (P(2*k,"z"),P(2*a,"x"),P(2*a+1,"y"),P(2*b,"y"),P(2*b+1,"x"),P(2*c+1,"z")): o=mul(o,f)
        W.append(o)
    R=C=Id
    for i in range(2): R=mul(R,mul(link(T.at(i,0),"x"),link(T.at(i+1,0),"z")))
    for j in range(3): C=mul(C,mul(link(T.at(0,j),"y"),link(T.at(0,j+1),"z")))
    rng=np.random.default_rng(1); lev={}; X0=rng.normal(size=(d,40))+0j
    for g in itertools.product((1,-1),repeat=8):
        if np.prod(g[:6])<0: continue
        v=X0
        for sg,o in zip(g,W+[R,C]): v=(v+sg*act(o,v))/2
        U,S,_=np.linalg.svd(v,full_matrices=False); assert (S>1e-8).sum()==32; U=U[:,:32]
        lev[g]=np.linalg.eigvalsh(U.conj().T@sum(c*act(o,U) for c,o in H))
    def match(sign):
        best=None
        for mr,mc in itertools.product((1,-1),repeat=2):
            worst=0; odd=[]
            for g,ref in lev.items():
                s=T.sv([(1-sign*x)//2 for x in g[:6]],(mr*g[6],mc*g[7]),J) if np.prod([sign*x for x in g[:6]])>0 else None
                f=[np.sort([-s.sum()+2*np.dot(o,s) for o in itertools.product((0,1),repeat=6) if sum(o)%2==p]) for p in (0,1)]
                e=[abs(x-ref).max() for x in f]; worst=max(worst,min(e)); odd.append((g,int(np.argmin(e))))
            if best is None or worst<best[0]: best=(worst,odd,(mr,mc))
        return best
    good,odd,sg=match(1); wrong=match(-1)[0]; T.relations()
    rule=sum(T.physical([(1-x)//2 for x in g[:6]],g[6:])==(p==0) for g,p in odd)
    say(good<1e-11 and wrong>1e-3 and sg==(1,1),f"A 2x3 torus: largest difference of the 4096 levels {good:.1e}; wrong variant W_p -> -W_p: {wrong:.1e}, refused")
    say(rule==128,f"A rule for the vacua that are spin states: right in {rule} of 128 sectors")
    two=[p for g,p in odd if sum(x<0 for x in g[:6])==2]; zero=[p for g,p in odd if min(g[:6])>0]
    print(f"     sectors whose fermion vacuum is a spin state: {zero.count(0)} of {len(zero)} without fluxes, {two.count(0)} of {len(two)} with two fluxes")
def configs(T,rng,m=40):
    out=[]
    for q in range(1,T.N): f=np.zeros(T.N,int); f[[0,q]]=1; out.append(f)
    for k in range(m):
        f=(rng.random(T.N)<rng.uniform(.05,1)).astype(int); f[0]^=f.sum()%2
        if f.sum(): out.append(f)
    for f in (np.ones(T.N,int),np.array([(i+j)%2 for i,j in T.cell])): f[0]^=f.sum()%2; out.append(f)      # fluxes come in pairs
    return out
partA()
T=Torus(8,8); rng=np.random.default_rng(7); F=configs(T,rng); zero=np.zeros(64,int)
worst=0
for J in ((.2,.15,1.),(.02,-.33,1.)):
    for f in F[:70:23]+F[-3:]:
        m=T.M(f,(1,-1),J); t=m-np.eye(64); X=t+t.T+t.T@t; q=np.eye(64); c=1.; s=0.
        for k in range(400): s+=c*np.trace(q); q=q@X; c*=(.5-k)/(k+1)
        worst=max(worst,abs(s-T.sv(f,(1,-1),J).sum()))
say(worst<1e-10,f"B series in closed walks against the singular values, t=0.35: largest difference {worst:.1e}; row sum of the majorant is 1 at t=sqrt(2)-1={2**.5-1:.4f}")
for name,rat in (("1",1.),("0.3",.3),("0.1",-.1)):
    line=[]; dev=[]; wr=[]
    for t in (.4,.2,.1,.05):
        Jy=t/(1+abs(rat)); J=(rat*Jy,Jy,1.); u=(J[0]*J[1])**2/8; e0=T.nowind(zero,J); r=[(T.nowind(f,J)-e0)/f.sum()/u for f in F]
        line.append(f"{min(r):.4f}..{max(r):.4f}"); dev.append(max(abs(np.array(r)-1))/t**2); wr.append([max(abs(np.array(r)*k-1))/t**2 for k in (2,.5)])
    good=lambda d: max(d)<8 and abs(d[-1]-d[-2])<.2*d[-1]
    say(good(dev) and not any(good(d) for d in zip(*wr)),f"C Jx/Jy={name}: cost for each flux / (1/8), {len(F)} flux patterns, t=.4,.2,.1,.05: "+", ".join(line)+"; |ratio-1|/t^2 = "+", ".join(f"{d:.2f}" for d in dev))
print("     wrong variants refused in each line of C: 1/16 and 1/4 for each flux")
rows=[]
for L in range(5,13):
    U=Torus(L,L); J=(.15,.15,1.); w=0
    for f in [np.zeros(L*L,int)]+configs(U,rng,4)[-6:]:
        e=U.nowind(f,J); w=max([w]+[abs(-U.sv(f,h,J).sum()-e) for h in itertools.product((1,-1),repeat=2)])
    rows.append(w)
say(all(rows[k+2]<.3*rows[k] for k in range(6)),"D walks that wind, t=0.3, L=5..12: "+" ".join(f"{x:.1e}" for x in rows))
for L,lam,lo,hi in ((8,.05,.25,.26),(8,.1,.25,.26),(5,.2,-.12,-.1)):
    U=Torus(L,L).relations(); J=(lam,lam,1.); u=lam**4; z=np.zeros(L*L,int); e0=U.nowind(z,J); E0=U.lowest(z,J); P=configs(U,rng,0)[:L*L-1]
    a=min((U.lowest(f,J)-E0)/u for f in P); b=min((U.nowind(f,J)-e0)/u for f in P)
    say(lo<a<hi and b>.25,f"F {L}x{L} torus, Jx=Jy={lam}: lowest pair of fluxes at {a:.4f} Jx^2Jy^2/Jz^3 with all walks, {b:.4f} without those that wind"+(" (small torus: they cannot be ignored)" if L==5 else ""))
m=min(T.sv(f,h,J)[-1]-(J[2]-abs(J[0])-abs(J[1])) for J in ((.2,.2,1.),(.3,-.5,1.),(.05,.1,1.)) for f in F[::5]+[zero] for h in itertools.product((1,-1),repeat=2))
say(m>-1e-12,f"E smallest singular value minus (Jz-|Jx|-|Jy|): {m:.1e}")
print("RESULT","ALL PASS" if not bad else f"{bad} FAILED")
