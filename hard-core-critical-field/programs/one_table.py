# Program one for Table 1 and Figure 1: lower bounds of the threshold (Theorem 2.1) in ball arithmetic (Arb through python-flint).  usage: python3 one_table.py [control]
# A function f(h) of the hopping matrix is bounded by a function whose power series has coefficients >= 0 (poles 1/(k-x), powers of x = h/6); the function is found by a linear program and then proved on 80000 cells.
# The Green function comes from 20000 walk numbers and Watson's constant. Names: beta = b, mu2 = mu^2, jp = j_0, y0, s of Section 7, H of (7.3), th = Theta_0, G(k) = mean of 1/(k-x). control: every c multiplied by 1.15 (eight entries), all must be refused.
import json,sys,os,resource,time
import numpy as np
from fractions import Fraction as Fr
from flint import arb,ctx,fmpq
from scipy.optimize import linprog
ctx.prec=300; pi=arb.pi(); J=arb(12).sqrt(); ab=lambda q:arb(float(q))
NX=15; EX=[(i,j) for i in (2,4,8) for j in (0,8,12,16,20,24,27,30)]
MN=np.concatenate([[0.],np.geomspace(1e-6,1e-2,14)[:-1],np.geomspace(1e-2,60,24)])      # table of m ; pole k = 1+m/6
def green():       # enclosures of G(m)=mean 1/(k-x), x=h/6, k=1+m/6 : sum p_n k^(-2n-1)
    N=20000; ctx.prec=7000; u0,u1=arb(1),arb(3)/9; u=[u0,u1]                    # u_n = a_n/9^n ; the ball recurrence loses about 0.27 bits a step
    for n in range(N): u.append(((10*(n+1)**2+10*(n+1)+3)*u[-1]-(n+1)**2*u[-2])/(9*(n+2)**2))
    ctx.prec=300; gm=lambda x: arb(fmpq(x,24)).gamma(); W=arb(6).sqrt()/(32*pi**3)*gm(1)*gm(5)*gm(7)*gm(11)
    ks=[1+ab(m)/6 for m in MN]; ik=[1/(k*k) for k in ks]; pw=[1/k for k in ks]; s=[arb(0) for _ in ks]; c=arb(1); tot=arb(0); mom=[]
    for n in range(N+1):
        p=c*u[n]; tot+=p
        if n<NX: mom.append(p)
        for i in range(1,len(ks)):
            if pw[i]>1e-40: s[i]+=p*pw[i]
            pw[i]*=ik[i]
        c=c*(2*n+1)*(2*n+2)/(4*(n+1)**2)
    t=W-tot; assert t>0; out=[W]
    for i in range(1,len(ks)): out.append(s[i]+t*pw[i]*arb(.5,.5))
    return out,mom
def dn(x): return float(x.lower())*(1-1e-15)-1e-300 if x.lower()>0 else float(x.lower())*(1+1e-15)
def upf(x): return float(x.upper())*(1+1e-15)+1e-300
class Prot:
    def __init__(s,T,par):      # T and the parameters as exact fractions
        s.T=T; s.par=dict(s=Fr(par['s']),beta=Fr(par['beta']),mu2=Fr(par['mu2']),jp=Fr(par['jp']),y0=Fr(par['y0'])); assert 0<s.par['beta']<=Fr(1,6) and s.par['y0']>1; s.set()
    def set(s):
        q=s.par; f=lambda z:arb(fmpq(z.numerator,z.denominator)); c0=1-3*q['beta']; c1=q['beta']/2; ka=c0*c0+c1*c1/q['mu2']; p0=c0*c0/6; q0=2*c0*c1+6*c1*c1
        s.A={k:f(v) for k,v in dict(c0=c0,c1=c1,ka=ka,p0=p0,q0=q0,mu=36*q['mu2'],jp=q['jp'],y0=q['y0'],s=q['s'],beta=q['beta'],T=s.T).items()}; s.N={k:float(v.mid()) for k,v in s.A.items()}
    def fn(s,x,D,sq):       # returns c^2, m, S (x=h/6)
        y=x*x; m=1+D['mu']*y; return (D['c0']+6*D['c1']*x)**2,m,sq(D['jp']/D['ka']*m*(D['y0']-y)/(D['p0']+D['q0']*y))
    def H(s,x,D,sq):        # n/(4S)
        c2,m,S=s.fn(x,D,sq); return (D['ka']*c2*S+2*D['T']*c2+D['T']**2*m/S)/4
def cells(n0,rat):          # v=1-x in [0,2]: graded near 0, then equal steps
    e=[0.]; v=1e-7
    while v<.02: e.append(v); v*=rat
    e+=list(np.linspace(.02,2,n0)); return [(a,b) for a,b in zip(e[:-1],e[1:])]
def Emean(i,k,Gk,mom):   # mean of x^i/(k-x)
    return k**i*Gk-sum(k**(i-1-u)*(mom[u//2] if u%2==0 else 0) for u in range(i))
def majorant(P,Gf,momf):
    x=np.concatenate([1-np.geomspace(1e-9,.3,220),np.linspace(-1,.7,500),-1+np.geomspace(1e-6,.1,60)]); v=1-x; sq=np.sqrt; Hx=P.H(x,P.N,sq); M=MN/6; c2,m,S=P.fn(x,P.N,sq); mS=m/S
    # H1 = H/(1-x) <= sum q_j/(k_j-x)+ sum r_i x^i ; multiplied by (1-x)
    Ph=np.column_stack([v/(v+a) for a in M]+[v*x**i for i in range(NX)]+[v*x**i/(v+M[j]) for i,j in EX]); k1=.2/6; Gk=np.interp(k1,M,Gf)
    cost=np.array([Gf[i]+.15*((Gf[i]-Gk)/(k1-M[i]) if abs(k1-M[i])>1e-9 else 0) for i in range(len(M))]+[momf[i//2] if i%2==0 else 0.02 for i in range(NX)]+[Emean(i,1+M[j],Gf[j],momf)+.15*(Emean(i,1+M[j],Gf[j],momf)-Emean(i,1+k1,Gk,momf))/(k1-M[j]) for i,j in EX]); cost=np.maximum(cost,1e-6)
    r=linprog(cost,A_ub=-Ph/Hx[:,None],b_ub=-1.0011*np.ones(len(x)),bounds=(0,None),method='highs'); q=np.where(r.x>1e-13,r.x,0)
    y=np.linspace(0,1,300)[:-1]; xe=np.concatenate([np.sqrt(y),1-np.geomspace(1e-9,1e-3,60)]); 
    Pe=np.column_stack([.5/(1+a-xe)+.5/(1+a+xe) for a in M[1:]]+[xe**(2*i) for i in range(4)]); _,m2,S2=P.fn(xe,P.N,sq); mS=m2/S2
    r2=linprog(np.concatenate([Gf[1:],momf[:4]]),A_ub=-Pe/mS[:,None],b_ub=-1.0011*np.ones(len(xe)),bounds=(0,None),method='highs'); q2=np.where(r2.x>1e-13,r2.x,0); return q*1.0,q2*1.0
def verify(P,q,q2):
    D=P.A; sq=lambda z:z.sqrt(); M=[ab(m)/6 for m in MN]; bad=0; badv=[]; th=0.
    Q=[(ab(a),i) for i,a in enumerate(q) if a>0]; Q2=[(ab(a),i) for i,a in enumerate(q2) if a>0]; nm=len(MN); CE=cells(80000,1.0009); ctx.prec=80
    s2l=[]
    for a,b in CE:
        v=ab((a+b)/2)+arb(0,(b-a)/2*1.0000001); x=1-v; c2,m,S=P.fn(x,D,sq); val=arb(0)
        # monotone pieces: v/(v+k) increasing in v
        lo,hi=ab(a),ab(b)
        for z,i in Q: val+= z*(lo/(lo+M[i]) if i>0 else 1) if i<nm else z*(v*x**(i-nm)) if i<nm+NX else z*(x**EX[i-nm-NX][0]*(lo/(lo+M[EX[i-nm-NX][1]]) if EX[i-nm-NX][1]>0 else 1))
        if not val>P.H(x,D,sq): bad+=1; badv.append(a)
        t=c2+D['T']*m/S; th=max(th,upf(t))
        if a<=1.0:
            xl,xh=1-hi,1-lo; val=arb(0)
            if xl<0: xl=arb(0)
            for z,i in Q2: val+= z*(((1+M[i+1])/((1+M[i+1])**2-xl*xl)) if i<nm-1 else xl**(2*(i-nm+1)))
            if not val>m/S: bad+=1
            s2l.append((dn(xl*xl),upf(xh*xh),upf(S*S)))
    # S^2 <= A0+A1 y on [0,1], measure mean 1/6
    best=9e9
    for A1 in np.linspace(-60,60,481):
        A0=max(u-min(A1*l,A1*h) for l,h,u in s2l)
        if A0+A1/6<best: best=A0+A1/6
    if bad: print('bad cells at v',badv[:3],badv[-3:])
    ctx.prec=300; return bad,th*(1+1e-12),best*(1+1e-12)+1e-12
def run(P,G,mom,ratio=1.10):
    Gf=np.array([float(g.mid()) for g in G]); momf=np.array([float(m.mid()) for m in mom]); q,q2=majorant(P,Gf,momf); bad,th,Sb2=verify(P,q,q2); A=P.A
    if bad: return None,bad
    cs=1/(2*ab(Sb2).sqrt()); cc=A['c0']+A['c1']*J; r=ab(min(dn(cc),dn(cs/A['beta']))); Gn=r*A['c0']-r*r/2+r*A['c1']*J
    mS=sum((ab(a)*(G[i+1] if i<len(MN)-1 else mom[i-len(MN)+1]) for i,a in enumerate(q2) if a>0),arb(0)); F2=J*mS/4; mh=mS/2; sth=A['s']*ab(th)
    if not sth<1: return None,-1
    Q=[(ab(a),i) for i,a in enumerate(q) if a>0]; nm=len(MN); M=[ab(m)/6 for m in MN]
    mo=lambda i:mom[i//2] if i%2==0 else arb(0)
    ej=lambda i,l:Emean(i,1+M[l],G[l],mom)
    base=sum((z*(G[i] if i<nm else mo(i-nm) if i<nm+NX else ej(*EX[i-nm-NX])) for z,i in Q),arb(0))/6
    # extra factor: rho*kappa/6/(k1-x), rho*kappa = s th t/(1-p), p=(kappa+s th t)/(kappa+t) -> 1-p = t(1-s th)/(kappa+t): rho kappa = s th (kappa+t)/(1-s th)
    prod=[]
    for l in range(1,nm):
        k1=1+M[l]; v=arb(0)
        for z,i in Q:
            if i<nm:
                if i==l: v+=z*((G[i-1]-G[i])/(M[i]-M[i-1]))      # mean 1/(k-x)^2 <= difference quotient (convex)
                else: v+=z*(G[i]-G[l])/(M[l]-M[i])
            elif i>=nm+NX:
                e,u=EX[i-nm-NX]; v+=z*((ej(e,l-1)-ej(e,l))/(M[l]-M[l-1]) if u==l else (ej(e,u)-ej(e,l))/(M[l]-M[u]))
            else: e=i-nm; v+=z*(k1**e*G[l]-sum((k1**(e-1-u)*mo(u) for u in range(e)),arb(0)))
        prod.append(v/36)
    ts=[0.]; t=1e-6
    while t<7: ts.append(t); t*=ratio
    Psi=[0.]; psi0=None
    for a,b in zip(ts[:-1],ts[1:]):
        tb=ab(b); fac=sth/(1-sth); I=min(upf(prod[l-1]*fac*(ab(MN[l])+tb)) for l in range(1,nm)); w=1+A['s']*tb*mh; lam=w.log()/2
        val=dn(Gn/w-3*r*A['beta']*lam-base-ab(I)-F2); psi0=val if psi0 is None else psi0
        if val<=0: break
        Psi.append(dn(ab(Psi[-1])+A['s']*ab(val)*(tb-ab(a))))
    ts=ts[:len(Psi)]
    info=dict(v0=round(psi0,5),slope=round(psi0*float(P.par['s']),5),th=round(th,4),F1=round(float(base.mid()),4),F2=round(float(F2.mid()),4),G=round(float(Gn.mid()),4),pieces=len(ts))
    return (ts,Psi),info
def flux(ts,Psi,g2,r,c,n=9000):
    # condition (6.4) of the paper with the concave polygon through (ts,Psi), in balls, on n cells growing geometrically from B1 to B2; 0 < B <= B1: mu_r(B) >= rB (B/4 <= (1-r)/(1+r)) and concavity; behind B2: mu_r >= -4((1+r^2)^(1/2)-1)
    ctx.prec=100; r=arb(fmpq(r.numerator,r.denominator)); c=arb(fmpq(c.numerator,c.denominator)); g2=arb(fmpq(g2.numerator,g2.denominator)); tl=np.array(ts); A_=[ab(t) for t in ts]; Y_=[ab(v) for v in Psi]
    lo=lambda z:arb(z.lower())
    def Ps(y):
        i=int(np.searchsorted(tl,float(y.mid()),side='right'))-1; i=min(max(i,0),len(tl)-1)
        if not A_[i]<=y: i-=1
        return Y_[-1] if i>=len(tl)-1 else lo(Y_[i]+(Y_[i+1]-Y_[i])/(A_[i+1]-A_[i])*(y-A_[i]))
    B1=arb((g2*c/300).mid())
    if not (B1/4<=(1-r)/(1+r) and Ps(lo(r*B1))>=c*B1): return False
    low=4*(c/r)*((1+r*r).sqrt()-1); B2=(g2*c+((g2*c)**2+2*g2*low).sqrt())*arb('1.0001'); f=(B2/B1)**(arb(1)/n); x=B1
    for _ in range(n):
        y=arb((x*f*arb('1.000001')).mid()); m=None; cell=arb(((x+y)/2).mid(),((y-x)/2*arb('1.000001')).upper())
        for i in range(4):
            al=cell/4+i*pi/2; v=lo(4*(1-al.cos()+r*al.sin())); m=v if m is None else (v if v<m else m)
        w=lo(c*m/r)
        if m>=0: q=Ps(m); w=q if q<w else w
        if not lo(w)+x*x/(2*g2)-c*y>=0: return False
        x=y
    return bool(x>=B2) and bool(B2*B2/(2*g2)-c*B2>=low)
if __name__=='__main__':
    CONTROL='control' in sys.argv[1:]; t0=time.time(); G,mom=green(); print("6 G(0) =",G[0].str(12),"%.0f s"%(time.time()-t0),flush=True); rows=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'table.json'))); bad=0
    if CONTROL: rows=[o for o in rows if o['T'] in ('0','0.2','0.4','0.6') and o['g2'] in ('1','100')]
    for o in rows:
        res,info=run(Prot(Fr(o['T']),o),G,mom); c=Fr(o['c'])*(Fr(23,20) if CONTROL else 1); ok=res is not None and flux(res[0],res[1],Fr(o['g2']),Fr(o['r']),c); bad+=not ok
        print(("CERTIFIED " if ok else "REFUSED   ")+"T = %s, g^2 = %s: c >= %.6f, H_0 >= %.6f"%(o['T'],o['g2'],float(c),float(c*Fr(o['g2']))),info if ok else "","%.0f s"%(time.time()-t0),flush=True)
    print("RESULT one_table: %d refused, memory %.0f MB"%(bad,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
    sys.exit(1 if bad else 0)
