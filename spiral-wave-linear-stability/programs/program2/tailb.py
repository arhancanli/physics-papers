"""SECOND PROGRAM for the tail (written from the statement of section 6, not from tail3.py). The expansion is not typed in by hand: the operator is applied to s^p r^-q B(l(r)) (s=lam-lam0, l=n/r) by a list of terms made by the program,
and the same list is used for matrices and for bounds of norms. Basis in l: Legendre polynomials (|P_n|<=1 on [-1,1]), Gauss nodes.
 P=(d_r+eta+iJ a(r))^2-(l+J/r)^2+1/(4r^2)+i om J-lam0-s+sum_q r^-q (FU_q+FV_q K_s), K_s=sum_p (-s)^p K^(p+1).   W=B00+B01/r+B02/r^2+s(B10+B11/r): B00 interpolates R=(A0-l^2)^-1, the others -R times the term of the same order that is still there.
 30 Dec 2026: (a) the leading symbol is bounded through (A0-l^2)B00-1=sum_i u_i(l)(l_i^2-l^2)R_i (the u_i sum to 1), not by the norms of its parts, which do not become small for large Im mu; (b) low rows and leak rows of all orders s^0 r^-q are added separately and
 combined by Pythagoras; (c) in the remainder every derivative in l is applied to the coefficient tables (matrix in the Legendre basis), (l d/dl)^2 B has its own table; (d) a corrector B02/r^2 (the first program has none) removes the largest low symbol; (e) the operator bound sums Chebyshev coefficients in l (|T_n|<=1; smaller than the Legendre coefficients), nodes and interpolation stay Gauss-Legendre.
 Statement checked for a disc |s|<=t: norm of P W-1 on r>=RA, sources |j|<=M, plus the commutator with the cut-off, is <=.5 for all n>=0.
usage: tailb.py SER lam0 t [lam0 t ..]   |   tailb.py SER boxes FILE.log OUT.log [MINUTES]   (all lines BOX of the first program)   |   tailb.py SER strip x0 x1 y0 y1 OUT.log   |   tailb.py SER self"""
import sys, os, time, resource, numpy as np
from numpy.polynomial import legendre as Lg
A_,B_,EP=.8,.05,.03; KEYS=[(0,0),(1,0),(0,1),(1,1),(2,0),(0,2)]                      # (a,b): d^a J^b, d=mu+i k J
def nb(X): a=np.abs(X); return np.sqrt(a.sum(-1).max(-1)*a.sum(-2).max(-1))*(1+1e-7)
def n2(X): return np.sqrt(np.linalg.eigvalsh(np.conj(np.swapaxes(X,-1,-2))@X)[...,-1].clip(0))*(1+1e-7)+1e-12
class TailB:
    def __init__(s,ser,M=40,lm=4.85,RA=29.,eta=.8,sg=1.9,nc=11,LP=50,WT=3):
        om=s.om=float(ser["omega"]); N=int(ser["N"]); s.a=a=ser["a"][:,0].real; Q=ser["Q"][:,0]; s.M,s.lm,s.RA,s.eta,s.sg,s.nc,s.LP,s.WT=M,lm,RA,eta,sg,nc,LP,WT; s.k=a[0]; s.J=np.arange(-M,M+1); s.L=2*M+1; s.R_=2*(M+LP)+1; s.lo=slice(LP,LP+s.L); nq=len(Q); g=1536; al=np.arange(-N,N+1); f=np.zeros((nq,g),complex); f[:,al%g]=Q; h=f/(1-1j*om*np.fft.fftfreq(g,1/g)); u,v=[(np.fft.ifft(z,axis=1)*g).real for z in (f,h)]
        P=2*nq-1; pr=lambda x,y: np.array([sum(x[i]*y[p-i] for i in range(max(0,p-nq+1),min(p,nq-1)+1)) for p in range(P)]); up=np.zeros((P,g)); up[:nq]=u; w=(u-v/A_); w[0]-=B_/A_; wp=np.zeros((P,g)); wp[:nq]=w
        uu,uw=pr(u,u),pr(u,w); s.fu,s.fv=(wp-2*uw+up-uu)/EP,-(up-uu)/(A_*EP)                                 # f_u=((1-2u)w+u(1-u))/eps, f_v=-u(1-u)/(a eps), w=u-(v+b)/a, order by order in 1/r
        s.nu,s.nv=[np.abs(z).max(1)*1.001 for z in (s.fu,s.fv)]; co=lambda z: np.fft.fft(z)/g; i=np.arange(-(M+LP),M+LP+1)[:,None]-s.J[None]; big=np.abs(i)>LP; s.U,s.V=[np.array([np.where(big,0,co(z)[i%g]) for z in F[:WT+1]]) for F in (s.fu,s.fv)]; far=np.abs(np.fft.fftfreq(g,1/g))>LP; s.cut=sum((np.abs(co(s.fu[q]))[far].sum()+1.2*np.abs(co(s.fv[q]))[far].sum()) for q in range(WT+1))
        x,_=Lg.leggauss(nc); y,wy=Lg.leggauss(nc+4); s.li,s.ly=lm*(1+x)/2,lm*(1+y)/2; s.nd=len(y); s.toc=np.array([(2*n+1)/2*wy*Lg.legval(y,np.eye(s.nd)[n]) for n in range(s.nd)]); vander=lambda z,n: np.array([Lg.legval(z,np.eye(n)[q]) for q in range(n)]).T
        inv=np.linalg.inv(vander(x,nc)); s.up=vander(y,nc)@inv; s.down=vander(x,s.nd)@s.toc; der=np.array([Lg.legval(y,Lg.legder(np.eye(s.nd)[n])) if n else 0*y for n in range(s.nd)]).T@s.toc*2/lm; s.th=np.diag(s.ly)@der; s.one=np.eye(s.nd); s.l1,s.l2=np.diag(s.ly),np.diag(s.ly**2); s.tr=np.polynomial.chebyshev.chebvander(y,s.nd-1); s.tch=np.linalg.inv(s.tr); s.gap=np.abs(s.up)*np.abs(s.li[None]**2-s.ly[:,None]**2); s.NT=40
    def terms(s,q,qmax):
        """P applied to r^-q B without F, K, s: list (power of 1/r, coefficient, a, b, matrix in l). E r^-m B=-(m+th) r^-(m+1) B is the explicit derivative"""
        T=[]; I,th=s.one,s.th; a=s.a; add=lambda m,c,i,b,Z: T.append((m,c,i,b,Z)) if m<=qmax else None
        add(q,1,2,0,I); add(q,-1,0,0,s.l2); add(q+1,-2,0,1,s.l1); add(q+2,-1,0,2,I); add(q+2,.25,0,0,I); add(q+1,-2,1,0,q*I+th); add(q+2,1,0,0,(q+1)*(q*I+th)+th@(q*I+th))
        for m in range(1,len(a)):
            add(q+m,2j*a[m],1,1,I); add(q+m+1,-1j*a[m],0,1,(q+m)*I+th+q*I+th)
            for n in range(1,len(a)): add(q+m+n,-a[m]*a[n],0,2,I)
        return T
    def point(s,l0,mu):
        d=s.d=mu+1j*s.k*s.J; s.K=1/(1+l0-1j*s.om*s.J); s.dg=1j*s.om*s.J-l0; A=(s.U[0]+s.V[0]*s.K)[s.lo]+np.diag(d*d+s.dg); return np.linalg.inv(A[None]-(s.li**2)[:,None,None]*np.eye(s.L))
    def app(s,p0,q0,B,out,low=False):
        """adds P(s^p0 r^-q0 B) to out[(p,q)], p+q<=WT; B: values at the nd nodes. low: only the rows |j|<=M"""
        W=s.WT; rows=s.L if low else s.R_; lo=slice(0,s.L) if low else s.lo; get=lambda p,q: out.setdefault((p,q),np.zeros((s.nd,rows,s.L),complex)); lin=lambda Z,X: X if Z is s.one else np.tensordot(Z,X,(1,0)); dv,Jv=s.d,s.J
        if p0+q0<=W: get(p0,q0)[:,lo]+=s.dg[:,None]*B
        if p0+1+q0<=W: get(p0+1,q0)[:,lo]-=B
        for m,c,i,b,Z in s.terms(q0,W-p0): get(p0,m)[:,lo]+=(c*dv**i*Jv**b)[:,None]*lin(Z,B)
        X=B.transpose(1,0,2).reshape(s.L,-1)
        for p in range(W+1):
            for q in range(W+1):
                if p0+p+q0+q>W: continue
                F=s.V[q]*((-1)**p*s.K**(p+1))+(s.U[q] if p==0 else 0); F=F[s.lo] if low else F; get(p0+p,q0+q)[...]+=(F@X).reshape(rows,s.nd,s.L).transpose(1,0,2)
        return out
    def build(s,l0,mu,R):
        """the four coefficient functions, values at the nd nodes, and P W-1"""
        ipl=lambda Z: np.tensordot(s.up,Z,(1,0)); dn=lambda Z: np.tensordot(s.down,Z,(1,0)); B={(0,0):ipl(R)}; W=s.WT; s.WT=2; t={}
        s.app(0,0,B[0,0],t,True)
        B[0,1]=ipl(-R@dn(t[0,1])); B[1,0]=ipl(-R@dn(t[1,0])); u={}; s.app(0,1,B[0,1],u,True); s.app(1,0,B[1,0],u,True); B[0,2]=ipl(-R@dn(t[0,2]+u[0,2])); B[1,1]=ipl(-R@dn(t.get((1,1),0)+u.get((1,1),0))); s.WT=W; return B
    def error(s,B):
        o={}; [s.app(p,q,Z,o) for (p,q),Z in B.items()]; o[0,0][:,s.lo]-=np.eye(s.L); return o
    # ---- bounds: tables n[key]=bound of |d^a J^b B| at the nd nodes, on a disc in mu
    def tabR(s,R,h,lim=.6):
        d,J=np.abs(s.d)[:,None],np.abs(s.J)[:,None]; a=np.abs(R); f=lambda w: np.sqrt((w*a).sum(-1).max(-1)*(w*a).sum(-2).max(-1))*(1+1e-7); t={(i,b):f(d**i*J**b*1.) for i,b in KEYS}; ka=2*h*t[1,0]+h*h*t[0,0]
        if ka.max()>lim: return None
        v=1/(1-ka); o={}
        for i,b in KEYS: o[i,b]=v*(t[i,b]+(h*i*t[i-1,b] if i else 0)+(h*h*t[0,b] if i==2 else 0))
        return o
    def nterm(s,p0,q0,n,out,cap):                          # norms of all terms of P(s^p0 r^-q0 B) into out[p,q] (p+q<=cap), rows together
        Fu=s.nu; Fv=s.nv; k0=s.k0
        def put(p,q,z):
            if p+q<=cap: out[p,q]=out.get((p,q),0)+z
        put(p0,q0,(np.abs(s.dg).max())*n[0,0]); put(p0+1,q0,n[0,0])
        for m,c,i,b,Z in s.terms(q0,cap-p0): put(p0,m,abs(c)*np.abs(Z)@n[i,b])
        for q in range(min(len(Fu),cap+1)):
            put(p0,q0+q,Fu[q]*n[0,0])
            for p in range(cap+1): put(p0+p,q0+q,Fv[q]*k0**(p+1)*n[0,0])
        return out
    def tables(s,tR):                                      # tables of the four functions from the tables of R (at the nc nodes)
        up=np.abs(s.up); dn=np.abs(s.down); T={(0,0):{k:up@z for k,z in tR.items()}}; mk=lambda res: {k:up@(tR[k]*(dn@res)) for k in KEYS}; o=s.nterm(0,0,T[0,0],{},2); T[0,1]=mk(o[0,1]); T[1,0]=mk(o[1,0]); u=s.nterm(0,1,T[0,1],{},2); u=s.nterm(1,0,T[1,0],u,2); T[0,2]=mk(o[0,2]+u[0,2]); T[1,1]=mk(o[1,1]+u[1,1]); return T
    def rowlist(s,o,B):                                    # everything whose supremum is wanted, weights RA^-q, as Legendre coefficients in l
        cf=lambda Z: np.tensordot(s.tch,Z,(1,0)); d,J=s.d[:,None],s.J[:,None]; keys=sorted(o); L=[]
        for k in keys: L.append(cf(o.pop(k))*s.RA**-k[1])
        X=[]; sm=lambda Z: Z.astype(np.complex64)                                                    # tables: single precision (relative error below 1e-7, covered by the factor 1+1e-6 in sup)
        for (p,q),Z in sorted(B.items()): X+=[sm(cf(d**i*J**b*Z)*s.RA**-q) for i,b in KEYS]+[sm(cf(np.tensordot(y_,Z,(1,0)))*s.RA**-q) for y_ in (s.th,s.th@s.th)]
        return keys,L,X
    def sup(s,l0,sig,what,tol,signs=(1,-1),which=(0,1,2,3,4)):
        """suprema over the whole line of the norms of the Legendre coefficients: segments with 10-point interpolation, then chords, then the far bound; what: 'E' (symbols and tables) or 'B' (tables only)"""
        atoc=np.abs(s.tch); best=None; seg=[(0.,3.,.4),(3.,8.,.8),(8.,24.,1.4),(24.,70.,2.4)]; hi=np.ones(s.R_,bool); hi[s.lo]=False; s.nn=s.nbx=0; cap=s.WT
        def crude(tR):
            T=s.tables(tR); o={}
            if what=="E": [s.nterm(p,q,T[p,q],o,cap) for p,q in T]
            ks=sorted(o); r=[atoc@o[k]*s.RA**-k[1] for k in ks]; r=r+[r[i].copy() for i,k in enumerate(ks) if k[0]==0]
            if what=="E": r[0]=atoc@(s.gap@tR[0,0]); r[len(ks)]=atoc@(np.abs(s.up)@tR[0,0])*(s.nu[0]+s.nv[0]*s.k0+s.cut)
            for (p,q),n in sorted(T.items()): r+=[atoc@n[k]*s.RA**-q for k in KEYS]+[atoc@(np.abs(y_)@n[0,0])*s.RA**-q for y_ in (s.th,s.th@s.th)]
            return np.array(r)
        def arr(mu): R=s.point(l0,mu); s.chk=max(s.chk,np.abs((np.linalg.inv(R[0])+s.li[0]**2*np.eye(s.L))-((s.U[0]+s.V[0]*s.K)[s.lo]+np.diag(s.d**2+s.dg))).max()/1e4) if s.nn%50==0 else s.chk; s.nn+=1; B=s.build(l0,mu,R); o=s.error(B) if what=="E" else {}; k,L,X=s.rowlist(o,B); s.keys=k; return L+X,len(L)
        def val(C,m,old):
            r=[]
            for i,c in enumerate(C):
                parts=[c[:,s.lo],c[:,hi]] if (what=="E" and i<m and s.keys[i][0]==0) else [c]      # two rows in r for every order r^-q s^0
                for c_ in parts:
                    b=nb(c_)
                    if i<m: j=np.flatnonzero(b>(.003 if old is None else np.maximum(.003,old[len(r)]))); b[j]=np.minimum(b[j],n2(c_[j])) if len(j) else b[j]
                    r.append(b)
            if what=="E": n0=sum(k[0]==0 for k in s.keys); assert all(k[0]==0 for k in s.keys[:n0]); r=r[0:2*n0:2]+r[2*n0:m+n0]+r[1:2*n0:2]+r[m+n0:]      # order: symbols (low part for s^0), leak parts for s^0, tables
            return np.array(r)
        def upd(z):
            nonlocal best; best=z if best is None else np.maximum(best,z)
        def cover(x0,x1,y0,y1,w):
            G=None; st=[(x0+(x1-x0)*i/m,y0+(y1-y0)*q/n,(x1-x0)/m,(y1-y0)/n) for m,n in [(int(np.ceil((x1-x0)/w)),int(np.ceil((y1-y0)/w)))] for i in range(m) for q in range(n)]
            while st:
                a,b,p,q=st.pop(); s.nbx+=1; tR=s.tabR(s.point(l0,complex(a+p/2,b+q/2)),.5*np.hypot(p,q)*1.0000001)
                if tR is None:
                    if p<.012: raise ArithmeticError("pole")
                    st+=[(a+i*p/2,b+k*q/2,p/2,q/2) for i in (0,1) for k in (0,1)]; continue
                c=crude(tR); G=c if G is None else np.maximum(G,c)
            return G
        for sg in signs:
            for iseg,(a,b,rh) in enumerate(seg):
                if iseg not in which: continue
                while True:
                    try: M0=cover(sig-rh,sig+rh,*sorted((sg*(a-rh),sg*(b+rh))),.7*rh); break
                    except ArithmeticError: rh*=.75; assert rh>.05,"pole at the line"
                # the last rows (tables) are needed only roughly
                z=M0.sum(1); nE_=len(z)-s.NT; g=rh*min([.2]+[(tl/872./max(y_.max(),1e-9))**.1 for tl,y_ in ((tol,z[:nE_]),(.5,z[nE_:])) if len(y_)]); m=int(np.ceil((b-a)/g))+1; g=(b-a)/m; win=[]; V=None; D=0.
                for i in range(-4,m+5):
                    C,m_=arr(sig+1j*sg*(a+i*g)); V=val(C,m_,V) if V is None else (np.maximum(V,val(C,m_,V)) if 0<=i<=m else V); C=[C.pop(0).astype(np.complex64) for _ in range(len(C))]
                    if len(win)==2: D=np.maximum(D,np.array([nb(x-2*y+z) for x,y,z in zip(win[0],win[1],C)]))
                    win=win[-1:]+[C]; del C
                if what=="E": D=np.r_[D[:m_],D[:sum(k[0]==0 for k in s.keys)],D[m_:]]
                upd(V*(1+1e-6)+(.125+.0235*4+.0049*16+.00108*64)*D+872.*(g/rh)**10*M0+1e-6)
            if 4 not in which: continue
            x=seg[-1][1]; g=.04*x; old=None                                            # chords: |f|<=max(ends)+g^2/8 sup|f''|, f'' by Cauchy from the crude bound on discs of radius h
            while x<3e6:
                s.point(l0,sig+1j*sg*x); g=min(1.4*g,.3*x); R=s.point(l0,sig+1j*sg*(x+g/2))
                while True:
                    h=.22*(x-s.k*s.M); tR=s.tabR(R,g/2+h) if h>0 else None; c=crude(tR) if tR is not None else None
                    if c is not None:
                        z=(c*2/h**2*g*g/8).sum(1)
                        if (len(z)==s.NT or z[:-s.NT].max()<.012) and z[-s.NT:].max()<(4. if len(z)>s.NT else .6): break
                    g*=.7; assert g>1e-3; R=s.point(l0,sig+1j*sg*(x+g/2))
                C,m_=arr(sig+1j*sg*x); v=val(C,m_,None)*(1+1e-6); e=c*2/h**2*g*g/8; upd(v+e); 
                if old is not None: upd(v+old)
                old=e; x+=g
            y=x-s.k*s.M; c0=np.abs(s.dg).max()+s.lm**2+2*sig**2+s.nu[0]+s.nv[0]*s.k0; r=np.ones(s.nc)*1/(y*y-c0); z={(i,b):r*s.M**b*(1.02*y)**i for i,b in KEYS}; upd(crude(z)+old)      # +old: right end of the last chord; for all larger |Im mu|: |d_j|>=y, everything falls
        return best
    PARTS=tuple("E"+a+b for a in "+-" for b in "01234")+("B+","B-","P+","P-")
    def part(s,l0,name,tol=.0025):
        """suprema on a half line (E+0..E-4: symbols on Re mu=eta, five ranges of x; B: tables on Re mu=sg) or the pole-free strip (P)"""
        t0=time.time(); s.k0=np.abs(1/(1+l0-1j*s.om*np.arange(-400,401))).max(); s.chk=0.; g=1 if name[1]=="+" else -1; r=True; s.nn=s.nbx=0
        if name[0]=="E": r=s.sup(l0,s.eta,"E",tol,(g,),(int(name[2]),))
        elif name[0]=="B": r=s.sup(l0,s.sg,"B",.1,(g,))
        else:
            st=[(s.eta,y if g>0 else -y-.4,s.sg-s.eta,.4) for y in np.arange(0,24,.4)]
            while st:
                a,b,p,q=st.pop()
                if s.tabR(s.point(l0,complex(a+p/2,b+q/2)),.5*np.hypot(p,q),.95) is None:
                    if min(p,q)<.004: r=False; break
                    st+=[(a+i*p/2,b+k*q/2,p/2,q/2) for i in (0,1) for k in (0,1)]
            y=24.
            while y<3e4: h=.1*y; r&=s.tabR(s.point(l0,complex((s.eta+s.sg)/2,g*(y+h/2))),np.hypot(h/2,(s.sg-s.eta)/2),.95) is not None; y+=h
        return dict(r=r,nodes=(s.nn,s.nbx),chk=s.chk,sec=time.time()-t0,keys=getattr(s,"keys",None) if name[0]=="E" else None)
    def disc(s,l0,t,P=None):
        """bound of the error for |lam-l0|<=t from the six parts"""
        P=P or {q:s.part(l0,q) for q in s.PARTS}; RA=s.RA; s.k0=np.abs(1/(1+l0-1j*s.om*np.arange(-400,401))).max(); s.K=1/(1+l0-1j*s.om*s.J); s.dg=1j*s.om*s.J-l0; Ec=np.max([v["r"] for q,v in P.items() if q[0]=="E"],axis=0); e=Ec.sum(1); keys=P["E+0"]["keys"]; m=len(keys); n0=sum(k[0]==0 for k in keys); assert len(e)==m+n0+s.NT
        nE=tuple(sum(P[q]["nodes"][i] for q in s.PARTS if q[0]!="P") for i in (0,1)); low,leak=e[:n0].sum(),e[m:m+n0].sum(); e00=np.hypot(low,leak); by={p:sum(e[i] for i,k in enumerate(keys) if k[0]==p and p>0) for p in range(s.WT+1)}; tc=Ec[m+n0:].reshape(5,8,-1); tb=tc.sum(2)      # tables of B00,B01/r,B02/r^2,B10,B11/r: coefficients, sums
        # everything of weight p+q>WT: the list of terms with the suprema of the tables, all orders of the series
        cap=2*len(s.fu); rest=0.; g=np.maximum(P["B+"]["r"],P["B-"]["r"]).sum(1).reshape(5,8); pq=[(0,0),(0,1),(0,2),(1,0),(1,1)]; ones=np.ones(s.nd)
        for (p0,q0),z,zc in zip(pq,tb,tc):
            n={k:z[i] for i,k in enumerate(KEYS)}
            for m_,c,i,b,Z in s.terms(q0,cap):
                if p0+m_<=s.WT: continue
                w=(np.abs(s.tch@Z@s.tr)@zc[KEYS.index((i,b))]).sum()                                                          # Z in the Legendre basis, applied to the table of d^i J^b B
                if (i,b)==(0,0) and m_==q0+2 and Z is not s.one: w=min(w,(q0+1)*q0*z[0]+(2*q0+1)*z[6]+z[7])                 # second derivative: tables of th B and th^2 B
                rest+=t**p0*abs(c)*w*RA**-(m_-q0)*(1+1e-9)
            for q in range(len(s.nu)):
                if p0+q0+q>s.WT: rest+=t**p0*s.nu[q]*RA**-float(q)*n[0,0]
                for p in range(9):
                    if p0+p+q0+q>s.WT: rest+=t**(p0+p)*s.nv[q]*s.k0**(p+1)*RA**-float(q)*n[0,0]/(1-t*s.k0 if p==8 else 1)
            if p0+1+q0>s.WT: rest+=t**(p0+1)*n[0,0]
        al=sum(abs(s.a[q])*RA**-float(q) for q in range(1,len(s.a))); D=sum(t**p0*(z[1]+z[6]/RA+q0*z[0]/RA+al*z[2]) for (p0,q0),z in zip(pq,g)); W0=sum(t**p0*z[0] for (p0,q0),z in zip(pq,g)); com=np.exp(-(s.sg-s.eta)*5.5)*(2*D+6/1.5**2*W0)
        A=sum(t**p0*z[0] for (p0,q0),z in zip(pq,tb)); tot=e00+sum(t**p*by[p] for p in by)+rest+com+s.cut*2*A+1e-6; return dict(q=tot,e00=e00,low=low,leak=leak,by=[by[p] for p in range(1,s.WT+1)],rest=rest,com=com,A=A,pole=P["P+"]["r"] and P["P-"]["r"],nodes=nE,chk=max(v["chk"] for v in P.values()),sec=sum(v["sec"] for v in P.values()))
if __name__=="__main__":
    ser=np.load(sys.argv[1]); T=TailB(ser); show=lambda c,t,o: "disc %.5f%+.5fi t=%.4f: q2<=%.4f s^0 %.3f (low %.3f leak %.3f) by powers of s %s rest %.4f com %.4f |A| %.2f no poles %s nodes %s %.0f s"%(c.real,c.imag,t,o["q"],o["e00"],o["low"],o["leak"],np.round(o["by"],3).tolist(),o["rest"],o["com"],o["A"],o["pole"],o["nodes"],o["sec"])
    if sys.argv[2]=="self":                                # direct check: g=c e^{ixr}, differences in r with the potentials of the complete series
        rg=np.random.default_rng(11); worst=0; S=TailB(ser,M=16,LP=54,WT=4); N=int(ser["N"]); al=np.arange(-N,N+1); g_=1536
        for l0,s_,x,r0,n in ((-.1+.3j,.04-.03j,.7,40.,110),(.3-.2j,-.05,-3.,33.,40),(1.,.1j,5.,60.,200)):
            mu=S.eta+1j*x; R=S.point(l0,mu); B=S.build(l0,mu,R); o=S.error(B); c=rg.normal(size=S.L)+1j*rg.normal(size=S.L); c/=np.linalg.norm(c); at=lambda Z,r: np.tensordot(np.array([Lg.legval(2*n/r/S.lm-1,np.eye(S.nd)[i]) for i in range(S.nd)])@S.toc,Z,(0,0)); W=lambda r: sum(s_**p*r**-float(q)*(at(Z,r)@c) for (p,q),Z in B.items())*np.exp(1j*x*r); h=.02
            y=[W(r0+i*h) for i in range(-3,4)]; d2=(2*y[0]-27*y[1]+270*y[2]-490*y[3]+270*y[4]-27*y[5]+2*y[6])/(180*h*h); d1=(-y[0]+9*y[1]-45*y[2]+45*y[4]-9*y[5]+y[6])/(60*h); y=y[3]; ar=sum(S.a[i]*r0**-float(i) for i in range(len(S.a))); ap=sum(-i*S.a[i]*r0**-(i+1.) for i in range(len(S.a))); K=1/(1+l0+s_-1j*S.om*S.J); D=S.eta+1j*S.J*ar
            fu=sum(S.fu[q]*r0**-float(q) for q in range(len(S.fu))); fv=sum(S.fv[q]*r0**-float(q) for q in range(len(S.fv))); th=2*np.pi*np.arange(g_)/g_; e=np.exp(1j*np.outer(th,S.J)); lin=d2+2*D*d1+(1j*S.J*ap+D*D)*y+(.25-(n+S.J)**2)/r0**2*y+(1j*S.om*S.J-l0-s_)*y; f=e@lin+fu*(e@y)+fv*(e@(K*y)); fc=np.fft.fft(f)/g_; got=fc[np.arange(-(S.M+S.LP),S.M+S.LP+1)%g_]*np.exp(-1j*x*r0); got[S.lo]-=c
            err=sum(s_**p*r0**-float(q)*(at(Z,r0)@c) for (p,q),Z in o.items()); w=np.linalg.norm(got-err); worst=max(worst,w); print("lam0",l0,"s",s_,"r",r0,"n",n,"|P W-g| %.5e, symbols %.5e, difference %.1e"%(np.linalg.norm(got),np.linalg.norm(err),w))
        print("RESULT tailb self: largest difference %.1e: %s"%(worst,"PASS" if worst<2e-4 else "FAIL"))
    elif sys.argv[2]=="boxes":
        import pickle
        tend=time.time()+60*(float(sys.argv[5]) if len(sys.argv)>5 else 1e9); done=set(l.split()[1] for l in open(sys.argv[4]) if l.startswith("OK")) if os.path.exists(sys.argv[4]) else set(); L=[l.split() for l in open(sys.argv[3]) if l.startswith("BOX")]; out=open(sys.argv[4],"a"); pk=sys.argv[4]+".pkl"; H=pickle.load(open(pk,"rb")) if os.path.exists(pk) else dict(key="",P={},tm={}); new=0
        for l in L:
            v=[float(z.split("=")[1]) for z in l[1:5]]; key="%.6f,%.6f"%(v[0],v[1])
            if key in done: continue
            c=complex(v[0]+v[2]/2,v[1]+v[3]/2); t=.5*np.hypot(v[2],v[3])*(1+1e-9)
            if H["key"]!=key: H.update(key=key,P={})
            for q in T.PARTS:
                if q in H["P"]: continue
                if new and time.time()+1.1*H["tm"].get(q,1.)>tend: pickle.dump(H,open(pk,"wb")); print("CONT %d of %d, parts %s, MB %.0f"%(len(done),len(L),{a:round(b) for a,b in H["tm"].items()},resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); sys.exit()
                H["P"][q]=T.part(c,q); H["tm"][q]=H["P"][q]["sec"]; new+=1
            o=T.disc(c,t,H["P"]); ok=o["q"]<=.5 and o["pole"]; z="%s %s %s"%("OK" if ok else "BAD",key,show(c,t,o)); print(z,file=out,flush=True); print(z,flush=True); H.update(key="",P={})
            if ok: done.add(key)
        print("RESULT tailb %s: %d of %d discs of the first program confirmed: %s"%(os.path.basename(sys.argv[3]),len(done),len(L),"PASS" if len(done)==len(L) else "FAIL"))
    elif sys.argv[2]=="strip":                             # own covering of [x0,x1]x[y0,y1]: tailb.py SER strip x0 x1 y0 y1 OUT.log ; tiles inside the disc of radius .115+.22(x+.1), quartered when the bound is above .5
        x0,x1,y0,y1=map(float,sys.argv[3:7]); old=[l.split() for l in open(sys.argv[7])] if os.path.exists(sys.argv[7]) else []; old={tuple(z[1:5]):float([w for w in z if w.startswith("q2<=")][0][4:]) for z in old if z and z[0]=="OK"}; out=open(sys.argv[7],"a"); x=x0; area=0.; n=bad=0; worst=0.; t0=time.time()
        while x<x1-1e-12:
            r=min(1.6,.115+.22*(x+.1)); k=max(1,int(np.ceil((y1-y0)/(1.6*r)))); h=(y1-y0)/k; w=min(2*np.sqrt(r*r-h*h/4)*.98,x1-x); st=[(x,y0+i*h,w,h) for i in range(k)]
            while st:
                a,b,p,q=st.pop(); c=complex(a+p/2,b+q/2); t=.5*np.hypot(p,q)*(1+1e-9); key=("x=%.6f"%a,"y=%.6f"%b,"w=%.6f"%p,"h=%.6f"%q)
                if key in old: n+=1; area+=p*q; worst=max(worst,old[key]); continue              # finished in an earlier run with the same OUT.log
                o=T.disc(c,t); ok=o["q"]<=.5 and o["pole"]; z="%s x=%.6f y=%.6f w=%.6f h=%.6f %s"%("OK" if ok else "SPLIT",a,b,p,q,show(c,t,o)); print(z,file=out,flush=True); print(z,flush=True)
                if ok: n+=1; area+=p*q; worst=max(worst,o["q"])
                else:
                    bad+=1; assert t>.02,"radius too small"
                    st+=[(a+i*p/2,b+j*q/2,p/2,q/2) for i in (0,1) for j in (0,1)]
            x+=w
        print("RESULT tailb strip [%g,%g]x[%.7f,%.7f]: %d discs, %d split, q2<=%.4f, %.0f s: %s"%(x0,x1,y0,y1,n,bad,worst,time.time()-t0,"PASS" if abs(area-(x1-x0)*(y1-y0))<1e-7*(x1-x0) else "FAIL"))
    else:
        for i in range(2,2*(len(sys.argv)//2)-1,2): c,t=complex(sys.argv[i]),float(sys.argv[i+1]); print(show(c,t,T.disc(c,t)),"MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20),flush=True)
        print("RESULT tailb discs done")
