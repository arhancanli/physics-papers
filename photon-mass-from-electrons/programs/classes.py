"""A second program for the inequalities of Section 9, written earlier and separately, with another bookkeeping (terms found missing later were added): families are sorted by the
highest level that occurs in them (classes 1..K, K+1 = coherent states), and families with an odd number of quanta are counted separately. It is a check; the
proof in the paper uses bounds.py. Interval arithmetic (mpmath.iv). The certificate is a list of numbers; the program verifies that they satisfy all inequalities.
Usage: python classes.py           verifies both points, then the controls that must be refused
       python classes.py find      finds the numbers in floating point and writes them to certificate_classes.json"""
import sys,os,math,json,resource
from mpmath import iv,mp
iv.dps=18
class Fl:
    @staticmethod
    def mpf(x): return float(x[0]/x[1]) if isinstance(x,tuple) else float(x)
    sqrt=staticmethod(math.sqrt); exp=staticmethod(math.exp); pi=math.pi
class Iv:
    @staticmethod
    def mpf(x): return iv.mpf(x[0])/x[1] if isinstance(x,tuple) else iv.mpf(x)
    sqrt=staticmethod(iv.sqrt); exp=staticmethod(iv.exp); pi=iv.mpf([iv.pi.a,iv.pi.b])
def hi(t): return t if isinstance(t,float) else mp.mpf(t.b)
def lo(t): return t if isinstance(t,float) else mp.mpf(t.a)
def mx(*a):   # upper bound of the maximum
    b=a[0]
    for t in a[1:]:
        if isinstance(t,float): b=max(b,t)
        else: b=iv.mpf([max(lo(b),lo(t)),max(hi(b),hi(t))])
    return b
def run(C,lam0,om0,c0,e1,g,K,r1,eta,NB=40,NP=34,cand=None,iters=250,cr=(1,1)):
    # lam0, om0, c0, e1, g, r1, eta: pairs (numerator, denominator)
    q=C.mpf; lam0,om,c1,e1,g,r1,eta=[q(t) for t in (lam0,om0,c0,e1,g,r1,eta)]; one=q(1); half=q((1,2)); k0=one/C.sqrt(2*lam0); eps=C.exp(-k0*k0/2)
    PP=one/(2*om*om); H=c1/2; cr=q(cr); sq=[C.sqrt(q(j)) for j in range(K+NP+6)]; fct=[one]
    for j in range(1,NP+6): fct.append(fct[-1]*j)
    # weights: number states g^j (j<=K), above: circles of radius sqrt(j); W from the conversion at r1
    lf=[one]; 
    for j in range(1,K+NP+6): lf.append(lf[-1]/sq[j])            # 1/sqrt(j!)
    ck=[one]+[C.exp(q((j,2)))/lf[j]/(sq[j]**j) for j in range(1,K+NP+6)]
    e0=C.exp(-r1*r1/2); cv=sum((g**k*r1**k*lf[k] for k in range(1,K+1)),0*one)*e0; tl=sum((r1**j*lf[j]*ck[j] for j in range(K+1,K+NP+5)),0*one)*e0+q((1,10**9)); W=cv/(one-tl)
    if hi(tl)>=0.9: return dict(ok=0,fail=('weight',0,-9.,float(hi(tl))),it=-1,sig=0.)
    wt=[one]+[g**j if j<=K else ck[j]*W for j in range(1,K+NP+6)]
    cf=[0*one]+[wt[j]*lf[j] for j in range(1,K+NP+6)]; neg=sum((r1**j*mx((cf[j-1]-(j+1)*cf[j+1]),0*one) for j in range(1,K+NP+5)),0*one)
    if hi(neg)>=lo(cf[1]): return dict(ok=0,fail=('weight not monotone',),it=-1,sig=0.)
    Eh=eps*(one-9*k0*k0)/(k0*k0); J2=max(K+1,int(lo(Eh)))
    def X(v): # v dict j->value
        o={}
        for j,t in v.items():
            if j: o[j-1]=o.get(j-1,0*one)+sq[j]*t
            o[j+1]=o.get(j+1,0*one)+sq[j+1]*t
        return o
    def Y(v):
        o={}
        for j,t in v.items():
            if j: o[j-1]=o.get(j-1,0*one)+sq[j]*t
            o[j+1]=o.get(j+1,0*one)-sq[j+1]*t
        return o
    ab=lambda t:abs(t)
    vacX=[one]; v={0:one}
    for n in range(1,NP+1): v=X(v); vacX.append(v.get(0,0*one))
    v={0:one}; vacY=[0*one]
    for n in range(1,NP): v=X(v); vacY.append(Y(v).get(0,0*one))
    names=('X','Y','S','F','L','X2','YS'); AC=[]; ex={n:[] for n in names}; vc={n:[] for n in names}; up={n:[] for n in names}
    z0_=lambda k:0*one
    for k in range(K+1):
        pw=[{k:one}]
        for n in range(1,NP+1): pw.append(X(pw[-1]))
        nr=lambda v,sub=0*one:(sum((ab(t)*wt[j] for j,t in v.items() if j and j!=k),0*one)/wt[k]+(ab(v.get(k,0*one)-sub) if k else 0*one),(ab(v.get(0,0*one))/wt[k] if k else 0*one))
        add=lambda a,b,c:(a[0]+c*b[0],a[1]+c*b[1]); z=(0*one,0*one)
        S=z;F=z;L=z;YS=z
        for n in range(1,NP,2):
            S=add(S,nr(pw[n]),k0**(n-1)/fct[n]); YS=add(YS,nr(Y(pw[n]),vacY[n]),k0**(n-1)/fct[n])
        for n in range(2,NP+1,2):
            F=add(F,nr(pw[n],vacX[n]),k0**(n-1)/fct[n])
            if n>=4: L=add(L,nr(pw[n],vacX[n]),k0**(n-2)/(2*fct[n]))
        rem=q((1,10**7)); R_=z
        for n in range(3,NP,2): R_=add(R_,nr(pw[n]),k0**(n-1)/fct[n])
        AC.append((sq[k]*wt[k-1]/wt[k] if k>=2 else z0_(k), one/wt[1] if k==1 else 0*one, sq[k+1]*wt[k+1]/wt[k], R_[0]+rem, R_[1]+rem))
        for nme,t in zip(names,(nr(pw[1]),nr(Y({k:one})),S,F,L,nr(pw[2],one),YS)): ex[nme].append(t[0]+rem); vc[nme].append(t[1]+rem)
        def upv(lst):   # output norm in levels >= j, for every j
            acc={}
            for v,c in lst:
                for j,t in v.items():
                    if j and j!=k: acc[j]=acc.get(j,0*one)+ab(t)*c*wt[j]/wt[k]
            out=[0*one]*(K+3); run_=rem
            for j in range(max(acc) if acc else 0,0,-1):
                run_=run_+acc.get(j,0*one)
                if j<=K+1: out[j]=run_
                if j==J2: out[K+2]=run_
            return [rem if j==0 or not hi(out[j])>0 else out[j] for j in range(K+3)]
        odd=range(1,NP,2); ev=range(2,NP+1,2)
        up['X'].append(upv([(pw[1],one)])); up['Y'].append(upv([(Y({k:one}),one)])); up['S'].append(upv([(pw[n],k0**(n-1)/fct[n]) for n in odd])); up['F'].append(upv([(pw[n],k0**(n-1)/fct[n]) for n in ev]))
        up['L'].append(upv([(pw[n],k0**(n-2)/(2*fct[n])) for n in ev if n>=4])); up['X2'].append(upv([(pw[2],one)])); up['YS'].append(upv([(Y(pw[n]),k0**(n-1)/fct[n]) for n in odd]))
    vn={n:ex[n][0] for n in names}
    p=[one]+[fct[m]*C.exp(q((m,2)))/(sq[m]**m) for m in range(1,16)]; tail=lambda a,s:sum((a*k0**(m-s)/fct[m]*p[m] for m in range(s+1,15)),0*one)+q((1,10**7))
    def coh(u,y,ul,yl,far=False):  # u = sin(kappa x)/kappa; energy eps u^2 + y^2; upper bounds on the box [ul,u] x [yl,y], all kappa <= k0
        rl=mx(ul*ul+yl*yl,r1*r1) if not isinstance(u,float) else max(ul*ul+yl*yl,r1*r1); d=C.exp(-rl/2); t=k0*u
        x=C.pi/2*u if far or hi(t)>=0.95 else mn(C.pi/2*u, u*(one+t*t/6+q((3,40))*t**4+q((15,336))*t**6/(one-t*t)))   # arcsin series, rest by a geometric sum
        r=C.sqrt(x*x+y*y); s2=one if far else mn(one,t*t); sA=one if far else mn(one,2*t)
        o={'X':(2*x,p[1]),'Y':(2*y,p[1]),'S':(2*u,p[1]+tail(one,1)),'F':(2*u if far else mn(2*u,2*k0*u*u),p[1]*sA+k0/2*p[2]+k0*tail(one,2)),'L':(0*one,p[2]*((one-eps)/4+s2/2)+sA*k0/12*p[3]+tail(half,3)),'X2':(4*x*x,4*x*p[1]+p[2]),
           'YS':(4*u*y+2*s2,(2*y+k0+2*u)*p[1]+(y*k0+k0*k0/2+one)*p[2]+(2*y*k0*k0/6+k0**3/6+k0/2)*p[3]+2*(y+1)*tail(one,2))}
        e={};v={};dl={}
        for n,(a_,b_) in o.items():
            e[n]=a_+b_+d*vn[n]/W; v[n]=(a_*d+b_)/W; dl[n]=b_
        v['L']=v['L']+d*(k0*k0*(x**4/3+x*x/2)+r*k0*k0*(2*x**3/3+x/2))/W
        # joint bound of nu_S^2+nu_F^2: zeroth parts are 2u cos, 2u sin
        bs=e['S']-2*u+(1+q(1))*v['S']; bf=e['F']-o['F'][0]+(1+q(1))*v['F']; dl['SF']=4*u*u+4*u*C.sqrt(bs*bs+bf*bf)+bs*bs+bf*bf
        return e,v,dl
    def mn(a,b): return min(a,b) if isinstance(a,float) else (a if hi(a)<=hi(b) else b)
    def ulow(x): # lower bound of sin(kappa x)/kappa for all kappa<=k0, x<=pi/(2 kappa)
        t=k0*x; s=one-t*t/6; a=2*x/C.pi
        return x*s if (lo(s)>hi(2/C.pi)) else a
    boxes=[]; r0_=r1*(one-k0*k0*r1*r1/6); rs=[r0_]
    for i in range(NB): rs.append(r0_*C.exp(q((i+1,NB))*q((27,10))))
    th=[C.pi/2*q((i,NB//2)) for i in range(NB//2+1)]; import mpmath
    cs=lambda t:(math.cos(t) if isinstance(t,float) else iv.cos(t)); sn=lambda t:(math.sin(t) if isinstance(t,float) else iv.sin(t))
    for i in range(NB+1):
        for j in range(NB//2):
            i2=min(i+1,NB); x2,x1=rs[i2]*cs(th[j]),rs[i]*cs(th[j+1]); y1,y2=rs[i]*sn(th[j]),rs[i2]*sn(th[j+1]); x1=x1 if lo(x1)>0 else 0*one
            E=y1*y1+eps*x1*x1; e,v,dl=coh(x2,y2,x1,y1,far=(i==NB)); boxes.append((E,e,v,dl,x1,y1))
    atoms=[(q(k),{n:ex[n][k] for n in names},{n:vc[n][k] for n in names},None,q(k),0*one) for k in range(1,K+1)]+boxes
    Eh=eps*(one-(k0*q(1))**2)/(k0*k0)      # energy of a coherent state within distance 1 of |A|=pi ; larger m below

    P4=('X','Y','S','F'); rt=[C.sqrt(t[0]) for t in atoms]; pf=1/(C.pi*C.sqrt(2*lam0)); cub=c1*q((3,10)); PAIRS=((12*PP,'X','X'),(10*H,'S','Y'),(10*H,'Y','S'),(10*H*cr,'F','Y'),(10*H*cr,'Y','F')); z0=0*one
    def mn2(l):
        b=l[0]
        for t in l[1:]: b=min(b,t) if isinstance(t,float) else iv.mpf([min(lo(b),lo(t)),min(hi(b),hi(t))])
        return b
    rem_=q((1,10**6)); idt={id(t):k for k,t in enumerate(atoms)}
    def step(U,sp,O):
        # O[j]: the same bound for families with an odd number of quanta; only these contain the single quantum (energy 1)
        # U[j], j=1..K+1: bound of the mass of all families through a given bond with class >= j; sp: families that contain a face
        sg=U[1]; o1=O[1]; ms=(sg+o1)/2; M=lambda f:mx(*[f(t) for t in atoms]); nu=lambda t,n:t[1][n]+(1+ms)*t[2][n]
        qn={n:M(lambda t:nu(t,n)/t[0]) for n in P4}; vq={n:M(lambda t:t[2][n]/t[0]) for n in names}; qh={n:mx(*[nu(t,n)/w for t,w in zip(atoms,rt)]) for n in P4}; vh={n:mx(*[t[2][n]/w for t,w in zip(atoms,rt)]) for n in P4}
        en2=[t[0] if k>0 else 2*one for k,t in enumerate(atoms)]       # energy of a family that is not a single quantum
        q2={n:mx(*[nu(t,n)/w for t,w in zip(atoms,en2)]) for n in P4}; v2={n:mx(*[t[2][n]/w for t,w in zip(atoms,en2)]) for n in names}
        mQ={n:q2[n]*sg+nu(atoms[0],n)/2*o1 for n in P4}; mv={n:v2[n]*sg+atoms[0][2][n]/2*o1 for n in names}
        ac=[(AC[k+1][0]+(1+ms)*AC[k+1][1],AC[k+1][2],AC[k+1][3]+(1+ms)*AC[k+1][4]) if k<K else ((nu(t,'S')+nu(t,'Y'))/2,)*2+(z0,) for k,t in enumerate(atoms)]
        m3=[mx(*[w[i]/e_ for w,e_ in zip(ac,en2)])*sg+ac[0][i]/2*o1 for i in range(3)]; tA,tC,tR=m3[0],g+m3[1],AC[0][3]+m3[2]; tau=q((56,100)); tr=q((1,10))
        ti={n:vn[n]+mQ[n] for n in P4}; JL=(1,2,K+1,'p'); Ec=mn2([t[0] for t in atoms[K:]])
        def cls(f,j):    # sup over a member of class >= j of f(atom at the bond)/energy(member)
            if j==1: return M(lambda t:f(t)/t[0])
            if j=='p': return M(lambda t:f(t)/(t[0]+4*e1))
            w=q(j) if j<=K else Ec
            return mx(*[f(t)/(t[0] if (k+1>=j) else t[0]+w) for k,t in enumerate(atoms)])
        qJ={j:{n:cls(lambda t:nu(t,n),j) for n in P4} for j in JL}; vJ={j:{n:cls(lambda t:t[2][n],j) for n in names} for j in JL}; mJ={j:(one if j==1 else (one/(4*e1) if j=='p' else one/(q(j) if j<=K else Ec))) for j in JL}
        def cost(t):
            v=nu(t,'L')+2*PP*nu(t,'X2')+c1*nu(t,'YS')+mv['L']+2*PP*mv['X2']+c1*mv['YS']
            vb=[]                       # per neighbour: [empty, excited]; neighbours: 8 with face and vertex, 4 with a face only, 2 with a vertex only
            for c,A,B in PAIRS:
                c_=c/12 if A=='X' else c/10
                vb.append((c_*(nu(t,A)*ti[B]+mv[A]*ti[B]+vh[A]*qh[B]*sg/2), c_*((nu(t,A)**2/2 if (t[3] is None or A not in ('S','F')) else t[3]['SF']/4)+(mv[A]*mv[B]+vh[A]*vh[B]*sg/2)/2), c_*((mv[A]*mv[B]+vh[A]*vh[B]*sg/2)/2)))
            vP,bP,_=vb[0]; ih=idt[id(t)]; fY=(c1*cr/2)*(tau*nu(t,'Y')**2/2+(mv['Y']*mv['F']+vh['Y']*vh['F']*sg/2)/2)*1
            if ih<K:
                a_,c_,r_=ac[ih]; sm=(c1/2)*(mv['S']*ti['Y']+mv['Y']*ti['S']+(vh['S']*qh['Y']+vh['Y']*qh['S'])*sg/2)
                vSY=c1*(a_*tA+c_*tC)+(c1/2)*(r_*ti['Y']+nu(t,'Y')*tR)+sm
                ss=mx(nu(t,'S'),nu(t,'Y')); bSY=(c1/2)*mx(a_*a_+c_*c_+r_*r_/(2*tr)+tr*nu(t,'Y')**2/2,tau*ss*ss)+vb[1][2]+vb[2][2]
                vH=vSY+vb[3][0]+vb[4][0]; bH=bSY+(c1*cr/2)*(nu(t,'F')**2/(2*tau))+vb[3][2]+fY
            else:
                vH=sum((w[0] for w in vb[1:]),z0); bH=(c1/2)*(t[3]['SF']/(2*tau)+nu(t,'Y')**2/(2*tau))+sum((w[2] for w in vb[1:]),z0)+fY
            v=v+8*mx(vP+vH,bP+bH)+4*mx(vP,bP)+2*mx(vH,bH); vF=vb[3][0]+vb[4][0]; bF=(c1*cr/2)*(nu(t,'F')**2/(2*tau))+vb[3][2]+vb[4][2]+fY; odd_=10*mx(vF,bF)
            ders=[]
            for J in JL:
                Q=qJ[J]; V=vJ[J]; m0=mJ[J]; der=(t[2]['L']+2*PP*t[2]['X2']+c1*t[2]['YS'])*m0+V['L']+2*PP*V['X2']+c1*V['YS']
                for c,A,B in PAIRS:
                    dq=Q[B]+sg*m0*vq[B]
                    der=der+c*mx(nu(t,A)*dq+m0*t[2][A]*ti[B]+V[A]*ti[B]+vq[A]*sg*dq+vh[A]*(qh[B]+sg*m0*vh[B])/2, m0*nu(t,A)*t[2][A]+vq[A]*V[B]*sg+vh[A]*vh[B]/4)
                ders.append(der+cub*m0)
            return v+nu(t,'X')**2/(eta*om*om)+4*nu(t,'X')*sp*pf+cub*nu(t,'Y')**2+2*cub+4*pf*sp*(1+mv['X']), ders, odd_
        cs_=[cost(t) for t in atoms]; ratio=[v[0]/t[0] for v,t in zip(cs_,atoms)]; slp={J:mx(*[v[1][a]/t[0] for v,t in zip(cs_,atoms)]) for a,J in enumerate(JL)}; SL=lambda j:slp[1] if j==1 else (slp[2] if j<=K else slp[K+1])
        th=[z0]; 
        for k in range(K): th.append(mx(th[-1],ratio[k]))
        th.append(mx(th[-1],*ratio[K:])); tp=mx(4*eta,4*ti['X']*pf)
        gmm0={J:sum((c*vn[A]*(qJ[J][B]+sg*mJ[J]*vq[B]) for c,A,B in PAIRS),z0) for J in JL}; GM=lambda j:gmm[1] if j==1 else (gmm[2] if j<=K else gmm[K+1]); crea=lambda f,qS,qY,qF,qX,eV:12*PP*vn['X']*qX+10*c1*(g*f(1)+(AC[0][3]*qY+g*f(2))/2)+5*c1*cr*(vn['F']*qY+vn['Y']*qF)
        gmm={}
        for J in JL:
            def f(i,J=J):
                w=(one if J==1 else (4*e1 if J=='p' else (q(J) if J<=K else Ec)))
                return mx(*[v_[i]/((e_ if J==1 else t[0]+w if J=='p' or k+1<J else t[0])) for k,(v_,e_,t) in enumerate(zip(ac,en2,atoms))])
            QJ=q2 if J==1 else qJ[J]; gmm[J]=crea(f,QJ['S'],QJ['Y'],QJ['F'],QJ['X'],0)
        gam=gmm[1]; gfull=sum((c*vn[A]*(qn[B]+sg*vq[B]) for c,A,B in PAIRS),z0); slope=slp[1]; kg=sum((c*vn[A]*(qn[B]+sg*vq[B]) for c,A,B in PAIRS[3:]),z0); ko=[z0]
        for k_ in range(K): ko.append(mx(ko[-1],cs_[k_][2]/atoms[k_][0]))
        ko.append(mx(ko[-1],*[v[2]/t[0] for v,t in zip(cs_[K:],atoms[K:])]))
        R0=vn['L']+2*PP*vn['X2']+c1*vn['YS']+12*PP*vn['X']*vn['X']+10*c1*(g*g+AC[0][3]*g)+10*c1*cr*vn['F']*vn['Y']+4*cub+4*vn['X']*sp*pf+(12*PP*vn['X']*nu(atoms[0],'X')+10*c1*(g*ac[0][1]+(AC[0][3]*nu(atoms[0],'Y')+g*ac[0][2])/2)+5*c1*cr*(vn['F']*nu(atoms[0],'Y')+vn['Y']*nu(atoms[0],'F')))/2*o1
        # raising: from levels <= i to >= j
        nmax={n:[z0]+[mx(*[nu(atoms[k-1],n)/sq[k] for k in range(1,i+1)]) for i in range(1,K+1)] for n in P4}
        umax={n:[None]+[[None]+[mx(*[up[n][k][j]/sq[k] for k in range(1,i+1)]) for j in range(1,K+3)] for i in range(1,K+1)] for n in P4}
        rr={n:[None]+[[None]+[mx(*[up[n][k][j]/max(k,2) for k in range(1,i+1)])+(up[n][1][j]/2*o1/sg if hi(sg)>0 else z0) for j in range(1,K+3)] for i in range(1,K+1)] for n in P4}
        def raise_(i,j):
            t=mx(*[(up['L'][k][j]+2*PP*up['X2'][k][j]+c1*up['YS'][k][j])/k for k in range(1,i+1)])
            for c,A,B in PAIRS:
                vac_=mx(*[(up[A][k][j]*ti[B]+nu(atoms[k-1],A)*(up[B][0][j]+rr[B][i][j]*sg))/k for k in range(1,i+1)])+mv[A]*(up[B][0][j]+rr[B][i][j]*sg)+vh[A]*umax[B][i][j]*sg/2
                both=(umax[A][i][j]*nmax[B][i]+nmax[A][i]*umax[B][i][j])/2
                t=t+c*(mx(vac_,both)+vn[A]*rr[B][i][j])
            return t+4*cub
        RA=[None]+[[None]+[raise_(i,j) if i<j else None for j in range(1,K+2)] for i in range(1,K+1)]
        pos=lambda w:max(0.,w) if isinstance(w,float) else iv.mpf([max(0,lo(w)),max(0,hi(w))])
        def solve(src,V,dens):
            new=[None]*(K+2)
            for j in range(K+1,0,-1):
                num=src[j]; prev=z0
                for i in range(1,j): num=num+V[i]*pos(RA[i][j]-prev); prev=RA[i][j]
                for i in range(j+1,K+2): num=num+V[i]*(th[i]-th[i-1])
                new[j]=num/dens[j]
            for j in range(2,K+2): new[j]=mn2([new[j],new[j-1]])      # class >= j is contained in class >= j-1
            return new
        dU=[None]+[1-th[j]-GM(j)-(SL(j)*sg if j>1 else z0) for j in range(1,K+2)]; dO=[None]+[1-th[j]-(gfull if j==1 else GM(j))-SL(j)*sg for j in range(1,K+2)]
        for nme,dd in (('U',dU),('O',dO)):
            for j in range(1,K+2):
                if lo(dd[j])<=0: return None,(nme,j,float(lo(dd[j])),float(hi(th[j])),float(hi(GM(j))),float(hi(SL(j)*sg)))
        sU=[None]+[(R0 if j==1 else up['L'][0][j]+2*PP*up['X2'][0][j]+c1*up['YS'][0][j]+sum((c*(up[A][0][j]*ti[B]+vn[A]*up[B][0][j]) for c,A,B in PAIRS),z0)+4*cub*(one if j<=2 else k0*k0)) for j in range(1,K+2)]
        rF=5*q2['Y']*4*c1*mx(*[up['F'][k][k+6] for k in range(0,K-4)])
        sO=[None]+[(sum((c*vn[A]*vn[B] for c,A,B in PAIRS[3:]),z0) if j==1 else sum((c*(up[A][0][j]*vn[B]+vn[A]*up[B][0][j]) for c,A,B in PAIRS[3:]),z0))+(kg*U[1]+sum((U[i]*(ko[i]-ko[i-1]) for i in range(1,K+2)),z0) if j==1 else (kg+ko[K])*U[max(1,j-6)]+(ko[K+1]-ko[K])*U[K+1])+rF*sg+(SL(1)*sg*U[j] if j>1 else z0) for j in range(1,K+2)]
        new=[None]+[t+sp for t in solve(sU,U,dU)[1:]]; newO=[None]+[t+sp for t in solve(sO,O,dO)[1:]]
        # top class: coherent states with energy >= J2; only these can be moved over the barrier (displacements up to 3; larger ones are in the remainder)
        wv=1+(1+ms)/W
        def crossing(t):
            D=t[3]; h_=12*PP*D['X']*ti['X']+5*c1*(D['S']*ti['Y']+D['Y']*ti['S']+D['F']*ti['Y']+D['Y']*ti['F'])
            b_=12*PP*D['X']*qh['X']+5*c1*(D['S']*qh['Y']+D['Y']*qh['S']+D['F']*qh['Y']+D['Y']*qh['F'])
            return (D['L']+2*PP*D['X2']+c1*D['YS']+h_)*wv/t[0]+b_*wv/(2*C.sqrt(t[0]))
        Tt=mx(*[crossing(t) for t in atoms[K:]])+rem_
        srcT=up['L'][0][K+2]+2*PP*up['X2'][0][K+2]+c1*up['YS'][0][K+2]+sum((c*(up[A][0][K+2]*ti[B]+vn[A]*up[B][0][K+2]) for c,A,B in PAIRS),z0)+4*cub*k0**4
        prev=z0
        for i in range(1,K+1): w=raise_(i,K+2); srcT=srcT+U[i]*pos(w-prev); prev=w
        Ut=(srcT+Tt*U[K+1])/dU[K+1]
        dX=p[1]; dS=p[1]+tail(one,1); rX=C.pi/(2*k0)
        rel=half*((p[2]/2+tail(half,2)+2*PP*(4*rX*p[1]+p[2])+c1*((2*rX+3)*p[1]+2*p[2]+p[3]*k0)+12*PP*dX*ti['X']+10*H*2*(dS*ti['Y']+dX*ti['S']+dS*ti['Y']+dX*ti['F']))*(1+(1+sg)/W)/Eh+(12*PP*dX*qh['X']+10*H*(dS*qh['Y']+dX*qh['S']+dS*qh['Y']+dX*qh['F']))/(2*C.sqrt(Eh)))+pf*dX*sp/Eh
        cross=8*rel*Ut*(1+sp/(4*e1))**8; den=1-mx(th[K+1],tp)-gmm['p']-slp['p']*U[1]-cross/e1
        if lo(den)<=0: return None,('denp',0,float(lo(den)),float(hi(th[K+1])),float(hi(gmm['p'])),float(hi(slp['p']*U[1])))
        nsp=4*rel*Ut*(1+sp/(4*e1))**8/den
        bond=min(float(lo(t[0]-v[0]-rel*((1+sp/(4*e1))**4-1)*t[0])) for t,v in zip(atoms,cs_)); face=float(lo(4*(e1*(1-tp)-cross)))
        # sector with one vertex of spin M/2-1, in units of c1: 6 eps - 6 (perturbation)
        orb=float(lo(6*eps-6*(k0*ti['F']+k0*ti['S']+k0*sg*(vq['F']+vq['S'])+q((1,100)))))
        return (new,nsp,newO),dict(bond=bond,face=face,orb=orb,sig=float(hi(new[1])),sp=float(hi(nsp)),Uh=float(hi(new[K+1])),Ut=float(hi(Ut)),Tt=float(hi(Tt)),J2=J2,O1=float(hi(newO[1])),th1=float(hi(th[1])),thh=float(hi(th[K+1])),gam=float(hi(gam)),slope=float(hi(slope*U[1])),R0=float(hi(R0)),W=float(hi(W)),rel=float(hi(rel)),natoms=len(atoms))
    if cand is not None:      # verification: the candidate is a super-solution
        U=[None]+[q(t) for t in cand[0]]; sp=q(cand[1]); O=[None]+[q(t) for t in cand[2]]; r,i=step(U,sp,O)
        if r is None: return dict(ok=False,fail=i)
        pa=list(zip(r[0][1:],U[1:]))+list(zip(r[2][1:],O[1:]))+[(r[1],sp)]; i['ok']=bool(all(hi(a)<=lo(b) for a,b in pa)); i['margin']=min(float(lo(b)/hi(a)) for a,b in pa); i['peak']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6; return i
    U=[None]+[z0]*(K+1); O=[None]+[z0]*(K+1); sp=z0
    for it in range(iters):
        r,i=step(U,sp,O)
        if r is None: return dict(ok=0,fail=i,it=it,sig=float(hi(U[1])))
        d=max(abs(hi(a)-hi(b)) for a,b in zip(r[0][1:]+r[2][1:],U[1:]+O[1:])); fa=1+1e-6; Uo=U[1:]+O[1:]+[sp]; U=[None]+[t*fa for t in r[0][1:]]; sp=r[1]*fa; O=[None]+[t*fa for t in r[2][1:]]
        if hi(U[1])>0.5: return dict(ok=0,fail=('grows',0,-1.,float(hi(U[K+1]))),it=it,sig=float(hi(U[1])))
        if all(hi(x)<=hi(y) for x,y in zip(r[0][1:]+r[2][1:]+[r[1]],Uo)): break      # super-solution reached (the old test d < 1e-10 could never be met once fa > 1)
    i['ok']=1; i['it']=it; i['cand']=([float(t) for t in U[1:]],float(sp),[float(t) for t in O[1:]]); return i
POINTS={'I':dict(lam=(18,1),om=(50,1),c=(396,100000),e=(1355,10000),g=(118,100),K=21,cr=(3,10)),'II':dict(lam=(20,1),om=(50,1),c=(4,1000),e=(1365,10000),g=(124,100),K=19,cr=(1,2))}
def call(C,p,c=None,cand=None): return run(C,p['lam'],p['om'],c or p['c'],p['e'],p['g'],p['K'],(23,10),(83,1000),NB=52,cr=p['cr'],cand=cand,iters=700)
def good(o): return bool(o['ok']) and min(o['bond'],o['face'])>=.34 and o['orb']>=3.9
if __name__=='__main__':
    F=os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificate_classes.json')
    if 'find' in sys.argv:
        ce={}
        for n,p in POINTS.items():
            r=call(Fl,p); print(n,r if not r['ok'] else {k:v for k,v in r.items() if k!='cand'}); ce[n]=r.get('cand')
        json.dump(ce,open(F,'w'))
    else:
        ce=json.load(open(F))
        for n,p in POINTS.items():
            o=call(Iv,p,cand=ce[n]); print(n,'PASSED' if good(o) else 'REFUSED',' '.join('%s=%.5g'%(k,o[k]) for k in ('bond','face','orb','sig','sp','Ut','W','margin') if k in o),o.get('fail',''),flush=True)
            o=call(Iv,p,c=(p['c'][0]*12,p['c'][1]*10),cand=ce[n]); print('  CONTROL c1 20 per cent larger, same numbers','PASSED (WRONG)' if good(o) else 'refused, as it must be',flush=True)
            r=call(Fl,p,c=(p['c'][0]*12,p['c'][1]*10)); print('  CONTROL c1 20 per cent larger, new search','PASSED (WRONG)' if r['ok'] else 'refused, as it must be',flush=True)
            dm=[[x*.97 for x in ce[n][0]],ce[n][1]*.97,[x*.97 for x in ce[n][2]]]; o=call(Iv,p,cand=dm); print('  CONTROL numbers 3 per cent smaller','PASSED (WRONG)' if good(o) else 'refused, as it must be',flush=True)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
