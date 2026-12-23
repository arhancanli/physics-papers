"""Program B for Proposition 3.2 (one block), written separately from program A and with another method.

Energies are roots of exact integer characteristic polynomials; the vectors f_-, f_+ come from the interval solution of (h-E)v=0; the integrals
over imaginary time are solved from the linear equations K1 X + X K2^T = b1 b2^T in ball arithmetic.  No floating-point eigenbasis is used.
In addition: symmetry of f_-, f_+ under the quarter turn and the reflections, other pair operators, and the number of localised electrons (Lemma 2.1).
usage: block_b.py [V]     V=2: the model of the paper;  V=0: plaquette without the localised electron (control, must be refused)
exit status 0: hypotheses proved;  2: refused
"""
import sys, resource
from flint import arb, arb_mat, fmpz_mat, fmpq, fmpq_mat, ctx
ctx.prec=256
V=int(sys.argv[1]) if len(sys.argv)>1 else 2          # glue coupling: tau(N-3)*V/2 ; t_p=3/4 ; U=2
# --- plaquette Fock space: state = bitmask, bit i = site i up, bit 4+i = site i down; c_a gives (-1)^(occupied bits below a)
def ann(a,st):
    return (None,0) if not st>>a&1 else (st^(1<<a),(-1)**bin(st&((1<<a)-1)).count('1'))
def cre(a,st):
    return (None,0) if st>>a&1 else (st|(1<<a),(-1)**bin(st&((1<<a)-1)).count('1'))
def secof(st): return (bin(st&15).count('1'),bin(st>>4).count('1'))
SEC={}
for st in range(256): SEC.setdefault(secof(st),[]).append(st)
def h2(q):          # 2*h as an integer matrix, h = ring hopping -1, U-term 2*sum (nu-1/2)(nd-1/2)
    b=SEC[q]; ix={s:i for i,s in enumerate(b)}; M=[[0]*len(b) for _ in b]
    for st in b:
        d=sum((2*(st>>i&1)-1)*(2*(st>>(4+i)&1)-1) for i in range(4)); M[ix[st]][ix[st]]+=d       # 2*(2*(1/4)*d)=d
        for o in (0,4):
            for i in range(4):
                j=(i+1)%4
                for x,y in ((i,j),(j,i)):
                    t,s=ann(o+y,st)
                    if s:
                        u,r=cre(o+x,t)
                        if r: M[ix[u]][ix[st]]-=2*s*r
    return M
def perm_state(p,st):      # c*_a -> c*_{p(a)} acting on ordered product (lowest bit leftmost)
    occ=[a for a in range(8) if st>>a&1]; im=[p[a%4]+4*(a//4) for a in occ]
    sg=(-1)**sum(im[i]>im[j] for i in range(len(im)) for j in range(i+1,len(im))); return sum(1<<a for a in im),sg
rot=[1,2,3,0]; r1=[2,1,0,3]; r2=[0,3,2,1]
levels={}; hm={}
for q in SEC:
    M=h2(q); hm[q]=M; n=len(M); assert all(M[i][j]==M[j][i] for i in range(n) for j in range(n))
    cp=fmpz_mat(M).charpoly(); fac=cp.factor()[1]; L=[]
    for f,mult in fac:
        for z,m in f.complex_roots(): assert z.imag.contains(0); L.append((z.real/2,mult*m,f))
    assert sum(x[1] for x in L)==n; levels[q]=sorted(L,key=lambda x:float(x[0].mid()))
half=arb(1)/2
def g(N): return (arb(9)/16+(arb(V)/2*(N-3))**2).sqrt()
e2,e4=levels[1,1][0],levels[2,2][0]; E2,E4=e2[0],e4[0]; mu=(E4-E2)/2-(g(4)-g(2))/2; e0=E2-g(2)-2*mu
print('V =',V,' E2 =',E2.str(18),' minimal polynomial of 2*E2:',e2[2]); print(' E4 =',E4.str(18),' of 2*E4:',e4[2]); print(' mu* =',mu.str(20))
rest=[]
for q,L in levels.items():
    N=sum(q)
    for i,(e,m,_) in enumerate(L):
        for sg in (-1,1):
            x=e+sg*g(N)-mu*N-e0
            if q in ((1,1),(2,2)) and i==0 and sg==-1: assert m==1 and x.contains(0); continue
            rest.append((x,N,q))
Gam=min((x[0].lower() for x in rest)); assert Gam>0
low=sorted(rest,key=lambda x:float(x[0].mid())); print('(H1): kernel dimension 2 (N=2 and N=4, sectors (1,1),(2,2)); all other levels >=',Gam.str(12,radius=False)); 
print('   next levels:',[(x[0].str(7,radius=False),'N=%d'%x[1]) for x in low[:6]])
# --- kernel vectors
def nullvec(q,E):
    M=hm[q]; n=len(M); A=arb_mat([[arb(M[i][j])/2-(E if i==j else 0) for j in range(n)] for i in range(n)])
    for r in range(n):
        k=[i for i in range(n) if i!=r]
        try: x=arb_mat([[A[i,j] for j in k] for i in k]).solve(arb_mat([[-A[i,r]] for i in k]))
        except ZeroDivisionError: continue
        v=[arb(0)]*n; v[r]=arb(1)
        for a,i in enumerate(k): v[i]=x[a,0]
        nn=sum((y*y for y in v),arb(0)).sqrt(); return {SEC[q][i]:v[i]/nn for i in range(n)}
fm,fp=nullvec((1,1),E2),nullvec((2,2),E4)
def gl(N):  # normalised lowest glue vector of [[V/2(N-3),-3/4],[-3/4,-V/2(N-3)]]
    a=arb(V)/2*(N-3); x,y=arb(3)/4,a+g(N); nn=(x*x+y*y).sqrt(); return (x/nn,y/nn)
gm,gp=gl(2),gl(4)
def dot(u,v): return sum((u[k]*v[k] for k in u if k in v),arb(0))
def Perm(p,v):
    o={}
    for st,x in v.items(): t,s=perm_state(p,st); o[t]=o.get(t,arb(0))+s*x
    return o
for nm,p in (('quarter turn',rot),('reflection 0<->2',r1),('reflection 1<->3',r2)): print('  ',nm,': <f-|R f-> =',dot(fm,Perm(p,fm)).str(8),' <f+|R f+> =',dot(fp,Perm(p,fp)).str(8))
def act(lst,v):     # lst of (coef, op, mode)
    o={}
    for c,op,a in lst:
        for st,x in v.items():
            t,s=op(a,st)
            if s: o[t]=o.get(t,arb(0))+c*s*x
    return o
rt=arb(2).sqrt()
let={}
for m,(x,y) in (('A',(0,2)),('E',(1,3))):
    for s in (0,1):
        let[m,s,1]=[(1/rt,cre,x+4*s),(-1/rt,cre,y+4*s)]; let[m,s,0]=[(1/rt,ann,x+4*s),(-1/rt,ann,y+4*s)]
tr=lambda l:(l[0],l[1],1-l[2])
# symmetry-adapted integer bases (parities under r1,r2)
def basis(q,pa,pb):
    cols=[];seen=set()
    for st in SEC[q]:
        o={}
        for a in (0,1):
            for b in (0,1):
                t,s=st,1
                if a: t,x=perm_state(r1,t); s*=x*pa
                if b: t,x=perm_state(r2,t); s*=x*pb
                o[t]=o.get(t,0)+s
        o={k:v for k,v in o.items() if v}
        if o and not (set(o)&seen): cols.append(o); seen|=set(o)
    return cols
B={}
for q in SEC:
    tot=0
    for pa in (1,-1):
        for pb in (1,-1):
            c=basis(q,pa,pb); tot+=len(c)
            if not c: continue
            ix={s:i for i,s in enumerate(SEC[q])}; M=hm[q]; K=[]
            for a in c:
                da=sum(x*x for x in a.values()); K.append([fmpq(sum(a[s]*M[ix[s]][ix[t]]*b[t] for s in a for t in b),2*da) for b in c])
            B[q,pa,pb]=(c,K)
    assert tot==len(SEC[q])
Nof=sum; cache={}
def KK(key):       # full k on (reduced plaquette) x glue
    c,K=B[key]; n=len(c); N=sum(key[0]); d=arb(V)/2*(N-3); sh=-mu*N-e0
    M=[[arb(0)]*(2*n) for _ in range(2*n)]
    for i in range(n):
        for j in range(n):
            for t in (0,1): M[2*i+t][2*j+t]+=arb(K[i][j])
        for t in (0,1): M[2*i+t][2*i+t]+=sh+(d if t==0 else -d); M[2*i+t][2*i+1-t]-=arb(3)/4
    return M
def comp(v,gv,key,dual):  # coordinates: dual -> B^T v ; else D^-1 B^T v
    out=[]
    for a in B[key][0]:
        x=sum((a[s]*v[s] for s in a if s in v),arb(0)); x=x if dual else x/sum(y*y for y in a.values()); out+=[x*gv[0],x*gv[1]]
    return out
def amp(i,j,left,right):   # <left| i e^{-sk} j |right> as list of (key,u,beta)
    L=act(let[tr(i)],left[0]); R=act(let[j],right[0]); out=[]
    if not L or not R: return out
    if secof(next(iter(L)))!=secof(next(iter(R))): return out
    q=secof(next(iter(L)))
    for pa in (1,-1):
        for pb in (1,-1):
            key=(q,pa,pb)
            if key in B:
                u,b=comp(L,left[1],key,True),comp(R,right[1],key,False)
                if all(x.contains(0) and x.rad()<1e-40 for x in u) or all(x.contains(0) and x.rad()<1e-40 for x in b):
                    EPS.append(max([float(x.rad()) for x in u+b])); continue        # exact zero by the reflections; see note
                out.append((key,u,b))
    return out
EPS=[0.]; maxn=0
def I(x,y):        # int_0^oo x(s) y(s) ds
    global maxn
    r=arb(0)
    for k1,u1,b1 in x:
        for k2,u2,b2 in y:
            K1,K2=KK(k1),KK(k2); n,m=len(K1),len(K2); maxn=max(maxn,n*m)
            A=[[arb(0)]*(n*m) for _ in range(n*m)]; rhs=[]
            for i in range(n):
                for j in range(m):
                    for l in range(n): A[i*m+j][l*m+j]+=K1[i][l]
                    for l in range(m): A[i*m+j][i*m+l]+=K2[j][l]
                    rhs.append([b1[i]*b2[j]])
            X=arb_mat(A).solve(arb_mat(rhs)); r+=sum((u1[i]*u2[j]*X[i*m+j,0] for i in range(n) for j in range(m)),arb(0))
    return r
Fm,Fp=(fm,gm),(fp,gp); J0=arb(0);Z=arb(0);F=arb(0);C0=arb(0);cnt=[0,0]
for i in let:
    for j in let:
        if i[2]==j[2]:
            a=amp(i,j,Fp,Fm) if i[2] else amp(i,j,Fm,Fp); x=I(a,a); J0+=x; cnt[0]+=bool(a)
        else:
            p,m=amp(i,j,Fp,Fp),amp(i,j,Fm,Fm); pp,mm,pm=I(p,p),I(m,m),I(p,m); Z+=(pp+mm-2*pm)/4; F+=(pp-mm)/4; C0+=(pp+mm+2*pm)/4; cnt[1]+=bool(p or m)
D=4*Z/J0
print('nonzero words: equal type %d, mixed %d of 64; largest linear system %d'%(cnt[0],cnt[1],maxn))
print('(H2) J0 =',J0.str(20)); print('    Delta =',D.str(20),' Delta<1:',bool(D<1)); print('    F =',F.str(20),'  C0=sum int m^2 =',C0.str(12))
def pairop(sgn,dist,v):   # sum_i sgn^i (c_{i+d,dn}c_{i,up}+c_{i,dn}c_{i+d,up}) v
    o={}
    for i in range(4 if dist else 4):
        j=(i+dist)%4
        for (dn,upp) in ((j,i),(i,j)):
            w=act([(1,ann,upp)],v); w=act([(sgn**i,ann,4+dn)],w)
            for k,x in w.items(): o[k]=o.get(k,arb(0))+x
    return o
ov=gm[0]*gp[0]+gm[1]*gp[1]
for nm,s,d in (('d(x2-y2), nearest neighbours (the operator D of the paper)',-1,1),('s, nearest neighbours',1,1),('s, on site',1,0),('d(xy) type, diagonals 02 minus 13',-1,2)):
    print('(H3) 2<f-|D f+> for',nm,'=',(2*ov*dot(fm,pairop(s,d,fp))).str(15))
print('    glue overlap <g2|g4> =',ov.str(12))
# --- number of localised electrons per block (Lemma 2.1), both kinds of blocks, nu=0, G=6: exact energies of the physical block Hamiltonian
def glue_numbers():
    G=arb(6); low=[]
    for name,pot,xp in (('even',-2-mu,arb(-6)),('odd ',-2+mu,arb(-10))):
        E=[]
        for ng in range(5):
            best=None
            for q,L in levels.items():
                N=sum(q); a=(V*N+xp)/2; r=(a*a+arb(9)/16).sqrt(); lo,hi=a-r,a+r          # one electron on p,p'
                gl_=[arb(0),lo,2*lo,2*lo+hi,2*lo+2*hi][ng]+G*(ng*(ng-1)//2)                   # G counts the pairs of localised electrons
                x=L[0][0]+(N-2)+pot*N+gl_                                                      # U sum n n = U-term + N - 2 for U=2
                best=x if best is None or x.upper()<best.upper() else best                      # energies are compared through upper bounds of balls of radius < 1e-15
            E.append(best)
        m=min(float((E[k]-E[1]).lower()) for k in (0,2,3,4)); low.append(m)
        print('   ',name,'block: lowest energy with n=0..4 localised electrons, G=6:',[x.str(7,radius=False) for x in E],' n=1 is lowest by at least %.6f'%m)
    return min(low)
if V==2:
    gg=glue_numbers(); assert gg>0
ok=bool(J0>0) and bool(D<1) and not (2*ov*dot(fm,pairop(-1,1,fp))).contains(0)
txt='V=%d Gamma>=%s J0=%s Delta=%s F=%s ; memory %.0f MB'%(V,Gam.str(7,radius=False),J0.str(12),D.str(12),F.str(12),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
if not ok: print('REFUSED',txt); sys.exit(2)
print('RESULT program B:',txt)
