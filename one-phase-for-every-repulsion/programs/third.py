# third.py: third program for the dimerised Hubbard ring, written from the text of the paper alone (programs A and B were not read before).
# third.py rule FILE            : the rule of Section 4 in interval arithmetic for the stored numbers of EVERY line; thinnest lines
# third.py cover FILE U0 U1 r0 r1 : exact fractions of the printed decimals, holes, double lines, malformed lines
# third.py cells FILE i j k ... : own traces (3 cells), own trial vector (12 sites, INTEGER entries, exact sums), own floor, comparison with the line
# third.py point L b U1 U2 r1 r2: own floor for a cell that is not in the file (controls)
# third.py half U1 c r0 r1 ...  : Section 8 for the strips r0..r1..r2..
# third.py wind U r b           : Lemmas 2 and 3 by flux: winding weights of Tr K^n, n = 1,2,3 (FLOATING POINT)
import sys,os,time,resource
for z in ('VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS'): os.environ[z]='2'
import numpy as np, scipy.sparse as sp
from fractions import Fraction as Fr
from itertools import combinations
from mpmath import iv, mp
iv.prec=90; u=2.0**-53
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 2**10)
def I(z):
    if isinstance(z,Fr): return iv.mpf(z.numerator)/iv.mpf(z.denominator)
    return iv.mpf(z)
lo=lambda z: z.a; hi=lambda z: z.b
def pt(z): return iv.mpf(z)
# ---------- the rule: lower bound of the floor, or None
def f(y): return y*y/(2*(1-y)**2)
def level(T,rho,b):
    if not (T.a>0.5 and rho.b<1): return None
    w=(1+iv.sqrt(2*pt(T.a)-1))/2; w=pt(w.a)
    if not w.b<1: return None
    return (iv.log(w/(1-w))-iv.log((1+rho)/((1-rho)*w))/2)/b
def rule(L,b,x,y,W):
    b=I(b); x=pt(x); y=pt(y); W=pt(W)
    if not (x.a>-0.6931 and y.a>-0.6931 and W.a>=0.5 and W.b<=1): return None,0
    p=1-iv.exp(y); p=pt(max(p.b,mp.mpf(0)))
    if p.b>=0.5: return None,0
    pi=pt(f(p).b)
    if pi.b>=0.5: return None,0
    rho=pi/(1-pi); G=None; tm=9.
    def D(v): return pt((W**v+(1-W)**v).b) if W.b<1 else pt(1)
    for N in range(2*L,4*L+1):
        v=iv.mpf(N)/L; T=(1-rho)*iv.sqrt(1-pi)**v*iv.exp(v*x)/D(v)**2; g=level(T,rho,b); tm=min(tm,float(T.a))
        if g is None or g.a<=0: return None,tm
        G=g.a if G is None else min(G,g.a)
    q=1-(1-pi)*iv.exp(4*x)/D(iv.mpf(4))**2; q=pt(max(q.b,mp.mpf(0)))
    if q.b>=0.6: return None,tm
    p,q,bj=pi,pt(f(q).b),2*b
    for j in range(60):
        m=max(p.b,q.b)
        if m<=mp.mpf(10)**-9:
            m=pt(max(m,mp.mpf(10)**-40)); g=(iv.log(1/(5*m)-1)-iv.mpf('0.001'))/bj; return min(G,g.a),tm
        a1=pt((1-(1-q)*(1-p)**2).b)
        if a1.b>=0.6: return None,tm
        p1=pt(f(a1).b); a2=pt((1-(1-p1)*(1-q)**2).b)
        if a2.b>=0.6 or p1.b>=0.5: return None,tm
        q1=pt(f(a2).b); h=p/(1-p); h1=p1/(1-p1)
        T=((1-q)/(1+h1))**2*(1-h1)/(1+h*h)**2; g=level(T,h1,bj); tm=min(tm,float(T.a))
        if g is None or g.a<=0: return None,tm
        G=min(G,g.a); p,q,bj=p1,q1,2*bj
    return None,tm
# ---------- hard-core hops of k particles on a ring of 2n sites, closing bond with sign e; strong and weak part
def words(m,k): return [sum(1<<i for i in c) for c in combinations(range(m),k)]
def hops(m,k,e=1,phase=None):
    w=words(m,k); pos={s:i for i,s in enumerate(w)}; out=[]
    for par in (0,1):
        r,c,v=[],[],[]
        for i in range(par,m,2):
            j=(i+1)%m; s0=e if i==m-1 else 1
            for a,s in enumerate(w):
                if (s>>i)&1 and not (s>>j)&1:
                    t=pos[s^(1<<i)^(1<<j)]; z=s0*(phase if (phase is not None and i==m-1) else 1)
                    r+=[t,a]; c+=[a,t]; v+=[z,np.conj(z)]
        out.append(sp.csr_matrix((np.array(v) if v else np.zeros(0,int),(r,c)),shape=(len(w),len(w)))); out[-1].sum_duplicates()
    return w,out[0],out[1]
def nd(m,wa,wb):
    x=np.bitwise_xor.outer(np.array(wa),np.array(wb)); c=np.zeros_like(x)
    for i in range(m): c+=(x>>i)&1
    return m-c
HOP={}
def sector_H(m,ku,kd,U,r,eu,ed):
    for k,e in ((ku,eu),(kd,ed)):
        if (m,k,e) not in HOP: HOP[m,k,e]=hops(m,k,e)
    wa,As,Aw=HOP[m,ku,eu]; wb,Bs,Bw=HOP[m,kd,ed]
    Ia=sp.identity(len(wa),format='csr'); Ib=sp.identity(len(wb),format='csr')
    return (-(sp.kron(As,Ib)+sp.kron(Ia,Bs)).astype(float)-r*(sp.kron(Aw,Ib)+sp.kron(Ia,Bw)).astype(float)+sp.diags(0.5*U*nd(m,wa,wb).ravel())).tocsr()
def lower_levels(H,U):
    # rigorous lower bounds of the sorted eigenvalues. V=QP; Q^T H Q = E + [P,E]P^-1 + Q^T R P^-1; low and high part separated by
    # [[A,C],[C^T,B]] >= diag(A-|C|^2/eta, B-eta)
    n=H.shape[0]; E,V=np.linalg.eigh(H.toarray()); nV=np.sqrt(n)*1.0001; row=float(abs(H).sum(axis=1).max())*1.0001
    R=H@V-V*E; nR=np.linalg.norm(R)*1.0001+18*u*row*nV*1.01+3*U*n**.5*u*2
    S=V.T@V; S[np.diag_indices(n)]-=1; d=np.linalg.norm(S)*1.0001+(n+4)*u*nV*nV*1.01; assert d<1e-6
    wid=E[-1]-E[0]; low=E<max(U/2,6.); el=E[low]; wl=(el[-1]-el[0]) if len(el) else 0.
    base=(nR+d*d*wid)/(1-d)*1.01; fl=base+d*wl; ff=base+d*wid; eta=max(1e-7,ff)*max(1.,U/4)
    return np.where(low,E-fl-ff*ff/eta,E-ff-eta)-1e-15*(1+abs(E))
TR={}
def traces(L,b,U,r):
    # upper bounds of ln Z'(L,b), ln Z'(L,2b), ln Z'_ev(L,b)
    key=(L,b,U,r)
    if key in TR: return TR[key]
    m=2*L; Z={}
    for e in ((1,1),(1,-1),(-1,-1)):
        s1=s2=0.
        for ku in range(m+1):
            for kd in range(m+1):
                if (ku,kd)>(m-ku,m-kd): continue      # X of Section 5: (ku,kd) -> (m-ku,m-kd)
                mult=1 if (ku,kd)==(m-ku,m-kd) else 2
                if e[0]==e[1]:
                    if ku+kd==m and ku>kd: continue    # (ku,kd)->(kd,ku) for equal signs, N = m line: pairs already joined by X
                lam=lower_levels(sector_H(m,ku,kd,U,r,*e),U)
                s1+=mult*np.exp(-b*lam).sum(); s2+=mult*np.exp(-2*b*lam).sum()
        Z[e]=(s1*(1+3e-12),s2*(1+3e-12))
    a=np.log(Z[1,1][0])*(1+4e-16)+1e-15; c=np.log(Z[1,1][1])*(1+4e-16)+1e-15
    g=np.log((Z[1,1][0]+2*Z[1,-1][0]+Z[-1,-1][0])/4*(1+1e-15))*(1+4e-16)+1e-15
    if len(TR)>400: TR.clear()
    TR[key]=(a,c,g); return TR[key]
# ---------- own trial vector: matrix Psi(up word, down word), symmetric; integers, exact expectations
class Trial:
    def __init__(s,m):
        s.w,A,B=hops(m,m//2,1); s.As,s.Aw=A.astype(float),B.astype(float); s.Ai,s.Bi=A.astype(np.int64),B.astype(np.int64); s.nd=nd(m,s.w,s.w); s.x=None; s.U0=0.; s.its=0
    def vec(s,U,r,b):
        T=(s.As+r*s.Aw).tocsr(); D=0.5*U*s.nd
        def H(x): z=T@x; return D*x-z-z.T
        x=s.x if s.x is not None and s.U0<=U<=1.5*s.U0+1 else np.exp(-0.25*min(U,40)*s.nd.astype(float)/2); s.U0=U; x=x/np.linalg.norm(x); hx=H(x); p=hp=None; s.its=0
        for it in range(600):
            e=float((x*hx).sum()); res=hx-e*x; nr=np.linalg.norm(res); s.its=it
            if nr*nr*b<1e-6*min(1.,4/max(U,4)): break
            w=res/(D+max(-e,0.)*.3+4/(U+4.)); w-=x*(x*w).sum(); w/=np.linalg.norm(w); hw=H(w); B=[x,w]; HB=[hx,hw]
            if p is not None: B.append(p); HB.append(hp)
            k=len(B); M=np.array([[(B[i]*HB[j]).sum() for j in range(k)] for i in range(k)]); S=np.array([[(B[i]*B[j]).sum() for j in range(k)] for i in range(k)])
            ev,Q=np.linalg.eigh(S); ok=ev>1e-12; Q=Q[:,ok]/np.sqrt(ev[ok]); ee,c=np.linalg.eigh(Q.T@((M+M.T)/2)@Q); c=Q@c[:,0]
            p=sum(c[i]*B[i] for i in range(1,k)); hp=sum(c[i]*HB[i] for i in range(1,k)); x=c[0]*x+p; hx=c[0]*hx+hp
            n=np.linalg.norm(x); x/=n; hx/=n; n=np.linalg.norm(p); p/=n; hp/=n; x=(x+x.T)/2
            if it%40==39: hx=H(x)
        s.x=x; z=np.rint(x*2.0**27).astype(np.int64); z=np.maximum(z,z.T); nn=int((z*z).sum()); assert 2**53<nn<2**55
        hs=2*int((z*(s.Ai@z)).sum()); hw=2*int((z*(s.Bi@z)).sum()); d=int((s.nd*z*z).sum())
        return Fr(hs,nn),Fr(hw,nn),Fr(d,nn)
def read(fn): return [l.split() for l in open(fn) if l.strip() and l[0]!='#']
def corners(t): return [(t[2],t[4]),(t[2],t[5]),(t[3],t[4]),(t[3],t[5])]
def own(L,b,U1,U2,r1,r2,tr):
    vec=tr.vec((U1+U2)/2,(r1+r2)/2,b); X=[];Y=[];W=[];Es=[]; cs=[(U1,r1),(U1,r2),(U2,r1),(U2,r2)]; ac=[]
    for U,r in cs:
        E=-vec[0]-Fr(r)*vec[1]+Fr(U)/2*vec[2]; a,c,g=traces(L,b,U,r); ac.append((a,c,g)); e=I(E); Es.append(E)
        X.append((-I(b)*e-2*I(a)).a); Y.append((-2*I(b)*e-2*I(c)).a); W.append(iv.exp(I(g)-I(a)).b)
    w=max(W); w=mp.mpf(1) if w>1 else max(w,mp.mpf(0.5)); g,tm=rule(L,b,min(X),min(Y),w); return g,tm,min(X),min(Y),w,Es,ac
def stored(t):
    v=[float(z) for z in t]; L=int(t[0]); b=v[1]; X=[];Y=[];W=[];Es=[]
    for k,(U,r) in enumerate([(v[2],v[4]),(v[2],v[5]),(v[3],v[4]),(v[3],v[5])]):
        E=-I(v[6])-I(r)*I(v[7])+I(U)/2*I(v[8])+I(Fr(1,10000))/I(b); Es.append(E)
        X.append((-I(b)*E-2*I(v[9+k])).a); Y.append((-2*I(b)*E-2*I(v[13+k])).a); W.append(iv.exp(I(v[17+k])-I(v[9+k])).b)
    return L,b,v,min(X),min(Y),max(W),Es
if __name__=='__main__':
    t0=time.time(); mode=sys.argv[1]; a=sys.argv[2:]
    if mode=='rule':
        F=read(a[0]); bad=plain=0; out=[]
        for i,t in enumerate(F):
            if len(t)!=22: bad+=1; print('malformed',i); continue
            L,b,v,X,Y,W,_=stored(t); ok=all(np.isfinite(v)) and L==3 and b>0 and v[3]>v[2]>=0 and v[5]>v[4]>=0
            g,tm=rule(L,b,X,Y,max(min(W,mp.mpf(1)),mp.mpf(0.5))); good=ok and g is not None and g>=mp.mpf(v[21]) and v[21]>0; bad+=not good; plain+=rule(L,b,X,Y,mp.mpf(1))[0] is not None
            if not good: print('line',i,'refused',g,v[21])
            e=0.; s=0.016
            while s>2e-4:
                h,_=rule(L,b,X-e-s,Y-e-s,max(min(W,mp.mpf(1)),mp.mpf(0.5)))
                if h is not None: e+=s
                else: s/=2
                if e>.3: break
            out.append((e,i,tm,float(X),float(Y),float(W),v[21]))
        out.sort(); print('thinnest (allowed error in x and y, line, T, x, y, W, G):')
        for z in out[:22]: print('%.4f %5d T %.4f x %.4f y %.4f W %.4f G %.5g'%z, F[z[1]][2:6])
        print(f'with W = 1 (weight bound of Lemma 3 not used) {plain} of {len(F)} lines close')
        print(f'RESULT third rule: {len(F)} lines read, {len(F)-bad} accepted, {bad} refused, {time.time()-t0:.0f} s, peak {peak():.0f} MB','OK' if F and not bad else 'FAIL'); sys.exit(not(F and not bad))
    if mode=='cover':
        F=read(a[0]); mal=sum(len(t)!=22 or t[0]!='3' for t in F); U0,U1,r0,r1=map(Fr,a[1:5]); C=[tuple(Fr(z) for z in t[2:6]) for t in F]; dbl=len(C)-len(set(C)); hole=[]; G=[Fr(t[-1]) for t in F]; neg=sum(g<=0 for g in G)
        us=sorted({U0,U1}|{z for c in C for z in c[:2] if U0<z<U1}); area=Fr(0); overlap=0
        for p,q in zip(us,us[1:]):
            act=sorted((c[2],c[3]) for c in C if c[0]<=p and q<=c[1]); z=r0
            for s,t in act:
                if s>z: hole.append((p,q,z,s))
                if s<z and t>z and z>r0: overlap+=1
                z=max(z,t)
            if z<r1: hole.append((p,q,z,r1))
        print('first holes',[tuple(map(float,h)) for h in hole[:2]]); ok=bool(F) and U0<U1 and r0<r1 and not hole and not neg and not dbl and not mal
        print(f'RESULT third cover {a[1:5]}: {len(F)} lines, {len(us)-1} strips in U, holes {len(hole)}, double lines {dbl}, malformed lines {mal}, strips with partial overlap {overlap}, floors <= 0: {neg}, smallest floor {float(min(G)) if G else None}','OK' if ok else 'FAIL'); sys.exit(not ok)
    if mode in('cells','point'):
        F=read(a[0]) if mode=='cells' else [a]; idx=sorted({j for z in a[1:] for j in (range(int(z.split(':')[0]),min(len(F),int(z.split(':')[1]))) if ':' in z else [int(z)])}) if mode=='cells' else [0]; tr={}; n=bad=lit=0; rat=9.; ex=-9.; exE=-9.
        for i in idx:
            t=F[i]; v=[float(z) for z in t]; L=int(t[0]); tr.setdefault(L,Trial(4*L)); g,tm,X,Y,W,Es,ac=own(L,*v[1:6],tr[L]); n+=1
            if mode=='point': print('point',t,'x %.4f y %.4f W %.4f'%(X,Y,W),'T %.4f'%tm,'floor',None if g is None else float(g),'CLOSED' if g else 'REFUSED'); continue
            S=stored(t); dz=max(ac[k][j]-v[9+4*j+k] for j in range(3) for k in range(4)); dE=max(float((I(v[1])*(I(Es[k])-S[6][k])).b) for k in range(4)); l=dz<=0 and dE<=0
            good=g is not None and g>=mp.mpf(v[21]); bad+=not (good and l); lit+=l; ex=max(ex,dz); exE=max(exE,dE); rat=min(rat,float(g)/v[21] if g else 0)
            if not good or not l or len(idx)<=60: print('%d U %s %s r %s %s own floor %s stored %s | lnZ own-stored %.1e b(E own - stored) %.1e its %d %s%s'%(i,t[2],t[3],t[4],t[5],'%.6g'%g if g else None,t[21],dz,dE,tr[L].its,'ok' if good else 'BAD','' if l else ' (line not literally)'))
        if mode=='cells': print(f'RESULT third cells {idx[0] if idx else None} to {idx[-1] if idx else None}: {n} cells, own floor reached in {n-bad}, line literally confirmed {lit}, smallest own/stored {rat:.5f}, largest lnZ own-stored {ex:.2e}, largest b dE {exE:.2e}, {time.time()-t0:.0f} s, peak {peak():.0f} MB','OK' if n and not bad else 'FAIL'); sys.exit(not(n and not bad))
    if mode=='controls':
        tr=Trial(12); n=wrong=0
        def say(txt,closed,want):
            global n,wrong
            n+=1; wrong+=closed!=want; print(('ok   ' if closed==want else 'WRONG'),txt,'closed' if closed else 'refused')
        for U,r in ((0.,1.),(4.,1.),(16.,1.),(64.,1.),(0.,.5),(0.,.40),(0.,.35),(1.,.35),(-0.,.45)):
            best=-9.; c=False
            for b in ((5.,7.,9.,12.,16.) if U<=4 else (U/2,U,1.8*U,3*U)):
                g,tm,X,Y,W,_,_=own(3,b,U,U,r,r,tr); c|=g is not None; best=max(best,tm)
            say('single point U %g r %g, all b tried, best T %.3f'%(U,r,best),c,False)
        say('cell outside: U 0..0.125, r .35...36, b 9',own(3,9.,0.,.125,.35,.36,tr)[0] is not None,False)
        F=read(a[0]); t=F[71]; say('positive control: own numbers for line 71, b '+t[1],own(3,*map(float,t[1:6]),tr)[0] is not None,True); L,b,v,X,Y,W,Es=stored(t); ev=lambda X,Y,W,G:(lambda g:g is not None and g>=mp.mpf(G))(rule(L,b,X,Y,W)[0])
        say('line 71 as it stands',ev(X,Y,W,v[21]),True); say('line 71, floor raised by 2 per cent',ev(X,Y,W,1.02*v[21]),False); say('line 71, both exponents .0105 lower',ev(X-mp.mpf('.0105'),Y-mp.mpf('.0105'),W,v[21]*.01),False)
        say('line 71, W = 1 (weight bound of Lemma 3 not used)',ev(X,Y,mp.mpf(1),v[21]*.01),False)
        print(f'RESULT third controls: {n} cases, wrong {wrong}, {time.time()-t0:.0f} s, peak {peak():.0f} MB','OK' if n and not wrong else 'FAIL'); sys.exit(not(n and not wrong))
    if mode=='half':
        U1=Fr(a[0]); c=Fr(a[1]); rs=[Fr(z) for z in a[2:]]; n=0; bad=int(not(all(p<q for p,q in zip(rs,rs[1:])) and rs[0]>=0 and U1>12*(1+rs[-1]) and c>0)); best=None
        def Mop(m,ee):   # two parts; exchange on the closing bond times ee
            P=[]
            for par in (0,1):
                A=np.zeros((1<<m,1<<m),np.int64) if m<=6 else sp.lil_matrix((1<<m,1<<m),dtype=np.int64)
                for i in range(par,m,2):
                    j=(i+1)%m
                    for s in range(1<<m):
                        if (s>>i)&1!=(s>>j)&1: A[s,s]+=2; A[s^(1<<i)^(1<<j),s]+=2*(ee if i==m-1 else 1)
                P.append(A if m<=6 else A.tocsr())
            return P
        S3={e:Mop(6,e) for e in (1,-1)}; S6=Mop(12,1)
        for r1,r2 in zip(rs,rs[1:]):
            tau=6*(1+rs[-1]); kap=1+tau**2/(U1*(U1-tau)); X=[];Y=[];W=[]; sm=float((r1*r1+r2*r2)/2); A=(S6[0]+sm*S6[1]).astype(float)
            x=np.zeros(4096); N=[s for s in range(4096) if bin(s).count('1')==6]; x[N]=1; x[sum(1<<i for i in range(0,12,2))]+=9; x[sum(1<<i for i in range(1,12,2))]+=9
            for _ in range(900): x=A@x+2*x; x/=np.linalg.norm(x)
            z=np.rint(x*2.**26).astype(np.int64); nn=int((z*z).sum()); m0=Fr(int((z*(S6[0]@z)).sum()),nn); m1=Fr(int((z*(S6[1]@z)).sum()),nn)
            for r in (r1,r2):
                s=r*r; mu=m0+s*m1; B={}
                for e in (1,-1):
                    Mf=S3[e][0]+float(s)*S3[e][1]; ev,V=np.linalg.eigh(Mf); R=np.linalg.norm(Mf@V-V*ev)+np.linalg.norm(V.T@V-np.eye(64))*40+1e-11   # 64 x 64, |M| <= 24: all rounding far below 1e-11
                    for k in (1,2): B[e,k]=sum(iv.exp(I(k*c*kap)*(I(float(q))+I(float(R)))) for q in ev)+4096*iv.exp(-I(k*c*U1*(U1/2-tau)))
                e0=I(c*mu/(1+mu/(U1*U1))); X.append((e0-2*iv.log(B[1,1])).a); Y.append((2*e0-2*iv.log(B[1,2])).a); W.append(((B[1,1]+B[-1,1])/2/B[1,1]).b)
            g,tm=rule(3,c,min(X),min(Y),min(max(W),mp.mpf(1))); n+=1; bad+=g is None; best=g if best is None else (min(best,g) if g else best)
            print('strip %.5f %.5f x %.5f y %.5f W %.5f T %.4f floor %s / U'%(r1,r2,min(X),min(Y),max(W),tm,None if g is None else '%.5f'%g))
        print(f'RESULT third half U >= {a[0]}, c {a[1]}: {n} strips, refused {bad}, smallest floor {float(best) if best else None} / U, {time.time()-t0:.0f} s, peak {peak():.0f} MB','OK' if n and not bad else 'FAIL'); sys.exit(not(n and not bad))
    if mode=='wind':
        U,r,b=map(float,a[:3]); q=16; res=[]
        for L in (1,2,3):
            m=2*L; Z=[]
            for j in range(q//2+1):
                ph=np.exp(2j*np.pi*j/q); tot=0.
                for ku in range(m+1):
                    wa,As,Aw=hops(m,ku,1,ph); Ta=(As+r*Aw).toarray()
                    for kd in range(m+1):
                        wb,Bs,Bw=hops(m,kd,1); Tb=(Bs+r*Bw).toarray(); H=-np.kron(Ta,np.eye(len(wb)))-np.kron(np.eye(len(wa)),Tb)+np.diag(.5*U*nd(m,wa,wb).ravel()); tot+=np.exp(-b*np.linalg.eigvalsh(H)).sum()
                Z.append(tot)
            full=np.array([Z[min(j,q-j)] for j in range(q)]); w=np.fft.fft(full).real/q/Z[0]; res.append(w); print('n =',L,'ln Z %.6f'%np.log(Z[0]),'weights of winding_up 0..4:',' '.join('%.3e'%z for z in w[:5]))
        print('RESULT third wind: smallest weight %.2e, weight of winding_up 0 grows with n: %s'%(min(w.min() for w in res),[round(float(w[0]),6) for w in res]))
