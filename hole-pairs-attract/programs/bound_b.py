# PROGRAM B: lower bound for two holes, all spin states, even L>=64 (Section 3 of the paper). Python; own enumeration, own function, own test of the block.
# Site x*1024+y; configuration (q,F): holes at 0 and q>0, F sorted tuple of flipped sites. Claim E_L(2)-E_L(0) >= 2J(1+g)-e/10000, J in units of 1/1000.
# Rows: Python integers. Block: Cholesky factor rounded to multiples of 2^-23, its square computed without rounding error, the rest bounded by its Frobenius norm.
# usage: bound_b.py nS,nS2,nT,Q,B,h  J:g:e ...
import sys,time,resource
from array import array
import numpy as np, scipy.sparse as sp, scipy.linalg as sl
t0=time.time();UNIT=2**20 if sys.platform=='darwin' else 2**10;NB=(1024,1,-1024,-1);CI={}      # CI: one object per site number, to save memory
def hop(q,F,i,d):
    x=q if i else 0;y=x+d;o=0 if i else q
    if y==o:return None
    G=set(F)
    if y in G:G.discard(y)
    else:G.add(x)
    if i:h,k=0,y
    else:h,k=y,q
    D=k-h
    if D>0:return (D,tuple([CI.setdefault(z,z) for z in sorted([s-h for s in G])])),1
    return (-D,tuple([CI.setdefault(z,z) for z in sorted([s-k for s in G])])),-1
def broken(q,F):
    S=set(F);return sum(1 for s in F for d in NB if s+d!=0 and s+d!=q and s+d not in S)
adj=lambda q:1 if q in (1024,1) else 0
def moves(c):
    for i in (0,1):
        for k,d in enumerate(NB):
            r=hop(c[0],c[1],i,d)
            if r:yield r[0],r[1],k
OF=1<<15;VAL=[-1]*(1<<16);INL=[0]*(1<<16)
def near(holes,BE,emit):
    """all sets of flipped sites whose components touch the sites at distance 1,2 from the holes, at most BE broken bonds.
    Sites are decided one after the other, each site next to a hole together with its neighbours; a flipped site brings its neighbours into the list."""
    H=set(holes);L=[];val=VAL;inl=INL;hs=[h+OF for h in holes]
    for h in hs:inl[h]=1
    n1=[h+d for h in hs for d in NB]
    for s in n1:
        for z in (s,)+tuple(s+d for d in NB):
            if not inl[z]:inl[z]=1;L.append(z)
    n0=len(L);hn={}
    for s in n1:
        if s not in hs:hn[s]=hn.get(s,0)+1
    on=[]
    def rec(i,b,touch):
        if i==len(L):emit(b,[s-OF for s in on]);return
        s=L[i];w1=val[s+1024];w2=val[s-1024];w3=val[s+1];w4=val[s-1]
        e=b+(w1==1)+(w2==1)+(w3==1)+(w4==1)
        if e<=BE:val[s]=0;rec(i+1,e,touch);val[s]=-1
        e=b+(w1==0)+(w2==0)+(w3==0)+(w4==0)
        if e<=BE:
            t2=touch+hn.get(s,0);on.append(s)
            if i<n0 or 2*(len({(z+512)>>10 for z in on})+len({(z+512)&1023 for z in on}))-t2<=BE:
                val[s]=1;m=len(L)
                for d in NB:
                    if not inl[s+d]:inl[s+d]=1;L.append(s+d)
                rec(i+1,e,t2)
                while len(L)>m:inl[L.pop()]=0
                val[s]=-1
            on.pop()
    rec(0,0,0)
    for z in L+hs:inl[z]=0
def row(holes,on):
    """changes of the number of broken bonds for all hops"""
    H=set(holes);on=set(on);o=[]
    for x in holes:
        for d in NB:
            y=x+d
            if y in H:continue
            vy=y in on;new=not vy
            o.append(sum(1 for e in NB if x+e!=y and x+e not in H and ((x+e) in on)!=new)-sum(1 for e in NB if y+e!=x and y+e not in H and ((y+e) in on)!=vy))
    return tuple(sorted(o))
def patterns(holes):
    H=set(holes);n1=[];[n1.append(h+d) for h in holes for d in NB if h+d not in H and h+d not in n1]
    al=list(n1);[al.append(s+d) for s in n1 for d in NB if s+d not in H and s+d not in al]
    m=len(al);pos={s:i for i,s in enumerate(al)};bonds={frozenset((s,s+d)) for s in n1 for d in NB if s+d not in H};out=set()
    for st in range(0,1<<m,1<<19):
        idx=np.arange(st,min(1<<m,st+(1<<19)),dtype=np.int64);V=[((idx>>i)&1).astype(np.int8) for i in range(m)];b=np.zeros(len(idx),np.int16)
        for f in bonds:
            s,t=tuple(f);b+=V[pos[s]]!=V[pos[t]]
        D=[]
        for x in holes:
            for d in NB:
                y=x+d
                if y in H:continue
                vy=V[pos[y]];r=np.zeros(len(idx),np.int8)
                for e in NB:
                    if x+e!=y and x+e not in H:r+=V[pos[x+e]]==vy
                    if y+e!=x and y+e not in H:r-=V[pos[y+e]]!=vy
                D.append(r)
        D=np.sort(np.array(D),axis=0);code=b.astype(np.int64)
        for r in D:code=code*8+(r+3)
        for c in np.unique(code):
            c=int(c);L=[]
            for _ in D:L.append(c%8-3);c//=8
            out.add((c,tuple(L[::-1])))
    return out
BM=60
def rows_everywhere(T):
    one=set();cnt=[0]
    def em(b,on):cnt[0]+=1;one.add((b,row((0,),on)))
    near((0,),10,em);p1=patterns((0,));print('one hole: near sets',cnt[0],'patterns',len(p1),flush=True)
    R=set()
    def low(S,e0):
        for a,b,D in S:
            for e in e0:
                if b+e<=10:R.add((a,b+e,D))
    def high(S):
        for a,b,D in S:
            for z in range(max(11,b),BM+4):R.add((a,z,D))
    m=lambda A,B:tuple(sorted(A+B))
    low({(0,b+c,m(D,E)) for b,D in one for c,E in one},(0,4,6,8,10));high({(0,b+c,m(D,E)) for b,D in p1 for c,E in p1 if b+c<=BM+3})
    tot=ins=0
    for x in range(0,8):
        for y in range(max(x,1),8-x):        # 0<=x<=y, the other octant than in program A
            q=x*1024+y;A=set();B=set();c=[0,0]
            def em2(b,on):
                c[0]+=1;r=(adj(q),b,row((0,q),on));B.add(r)
                if (q,tuple(sorted(on))) in T:c[1]+=1
                else:A.add(r)
            near((0,q),10,em2);low(A,(0,));low(B,(4,6,8,10));tot+=c[0];ins+=c[1]
            if x+y<=4:high({(adj(q),b,D) for b,D in patterns((0,q))})
    print('two holes, distance<=7: near sets',tot,'in T',ins,'rows',len(R),'%.0f s'%(time.time()-t0),flush=True);return sorted(R)
def table(nS,nS2,nT,Qr,Br,hr):
    T={};L=[]
    def add(c):
        if c in T:return False
        T[c]=len(L);L.append(c);return True
    def ball(fr,n):
        for _ in range(n):
            nw=[]
            for c in fr:
                for e,s,k in moves(c):
                    if add(e):nw.append(e)
            fr=nw
        return fr
    s1=[(1024,()),(1,())];s2=[(1025,()),(1023,()),(2048,()),(2,())]
    for c in s1:add(c)
    f=ball(s1,nS)
    for c in s2:add(c)
    f+=ball(s2,nS2);NS=len(L);ball(f,nT);z=[]
    for x in range(0,Qr+1):
        for y in range(-Qr,Qr+1):
            q=x*1024+y
            if q<=0 or x+abs(y)>Qr:continue
            rr=[];near((0,q),Br,lambda b,on:rr.append((q,tuple(sorted(on)))))
            z+=[c for c in rr if add(c)]
    ball(z,hr);return T,L,NS
def main(cfg,jobs):
    T,L,NS=table(*cfg);N=len(L);bi=np.array([broken(*c) for c in L]);ai=np.array([adj(c[0]) for c in L])
    I=array('i');Jx=array('i');O={};ob=[];oa=[];og=[];oin=[];sb=[];cross=[]                      # cross: (i, outside index)
    ext=max(max([abs((s+512)>>10) for s in c[1]+(c[0],)]+[abs(((s+512)&1023)-512) for s in c[1]+(c[0],)]) for c in L)
    for i,c in enumerate(L):
        for e,s,k in moves(c):
            j=T.get(e)
            if j is None:
                if i<NS:raise SystemExit('S touches the outside of T')
                o=O.get(e)
                if o is None:
                    o=O[e]=len(ob);ob.append(broken(*e));oa.append(adj(e[0]));g=[]
                    for f,_,_ in moves(e):
                        jj=T.get(f)
                        if jj is None:g.append(broken(*f))
                        else:oin.append((o,jj))
                    og.append(g)
                cross.append((i,o))
            else:
                I.append(i);Jx.append(j)
                if i<NS and j<NS:sb.append((i,j,s,k))
    O=None;L=None;NO=len(ob);ob=np.array(ob);oa=np.array(oa);cross=np.array(cross);oin=np.array(oin)
    print('S',NS,'T',N,'next',NO,'extent',ext,'%.0f s  %.0f MB'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/UNIT),flush=True)
    R=rows_everywhere(T);T=None
    ra=np.array([r[0] for r in R]);rb=np.array([r[1] for r in R]);RD=np.array([list(r[2])+[999]*(8-len(r[2])) for r in R]);ok8=RD!=999;ri=np.where(ok8,np.clip(rb[:,None]+np.where(ok8,RD,0),0,BM),0)
    if (rb[:,None]+np.where(ok8,RD,0)).min()<0:raise SystemExit('negative b')
    K=sp.csr_matrix((np.ones(len(I)),(I,Jx)),shape=(N,N));lab=sp.csgraph.connected_components(K)[1];allok=True
    gm=sp.csr_matrix((np.ones(sum(map(len,og))),(np.repeat(np.arange(NO),[len(g) for g in og]),[min(b,BM) for g in og for b in g])),shape=(NO,BM+1))
    ob_=np.minimum(ob,BM);X=sp.csr_matrix((np.ones(len(cross)),(cross[:,0],cross[:,1])),shape=(N,NO));Yo=sp.csr_matrix((np.ones(len(oin)),(oin[:,0],oin[:,1])),shape=(NO,N))
    for j,g,e in jobs:
        J=j/1000;eta=-e/1e4;w=lambda b,a,x=0:J*b/2-a*J*(1+g)/4-eta-x
        G=np.ones(BM+1);hb=np.minimum(rb,BM)
        for it in range(500):
            s=(G[ri]*ok8).sum(1)/w(rb,ra,2e-3);n=np.full(BM+1,1e-9);np.maximum.at(n,hb,s);n=(n+G)/2;f=n.max();G=np.maximum(n/f,1e-9)
        wt=w(bi,ai);ph=np.exp(-.4*bi);st=min(.08,.9/(J*bi.max()/2+1));V=J*bi/2-ai*J*(1+g)/4
        for it in range(600):
            ph=np.maximum(ph+st*(K@ph-V*ph),1e-17);m=np.zeros(lab.max()+1);np.maximum.at(m,lab,ph);ph/=m[lab]
        ed=np.arange(NS,N);A=sp.diags(wt[NS:]-1e-4)-K[NS:,NS:];r0=K[NS:,:NS]@ph[:NS];r1=(X@G[ob_])[NS:];x0=np.zeros(N-NS);x1=np.zeros(N-NS);dg=wt[NS:]-1e-4;Kt=K[NS:,NS:]
        if dg.min()<=0:print('no',j,g,e);allok=False;continue
        for it in range(900):
            y0=(Kt@x0+r0)/dg;y1=(Kt@x1+r1)/dg;dd=np.abs(y1-x1).max()+np.abs(y0-x0).max();x0,x1=y0,y1
            if dd<1e-13:break
        u0=np.concatenate([ph[:NS],x0]);u1=np.concatenate([np.zeros(NS),x1]);sl_=(w(ob,oa)-1e-4)*G[ob_]-gm@G-Yo@u1;a0=Yo@u0
        kap=(a0/sl_).max()*1.0001 if sl_.min()>0 else -1
        if kap<=0:print('J',J,'g',g,'eta',eta,'no table: slack',sl_.min(),'G factor',f,flush=True);allok=False;continue
        U=[int(round(z*2**58)) for z in np.concatenate([ph[:NS],x0+kap*x1])];Gi=[int(round(kap*z*2**58)) for z in G]
        # integers decide. 40000*w = 20 j b - 10 a j(1+g) + 4 e
        wi=lambda b,a:20*j*int(b)-10*int(a)*j*(1+g)+4*e
        bad=[0]*5;bad[0]=sum(z<=0 for z in U)+sum(z<=0 for z in Gi);s=[0]*N
        for a,b in zip(I,Jx):s[a]+=U[b]
        for a,o in cross.tolist():s[a]+=Gi[min(int(ob[o]),BM)]
        bad[1]=sum(40000*s[i]>wi(bi[i],ai[i])*U[i] for i in range(NS,N));t=[sum(Gi[min(b,BM)] for b in g_) for g_ in og]
        for o,i in oin.tolist():t[o]+=U[i]
        bad[2]=sum(40000*t[o]>wi(ob[o],oa[o])*Gi[min(int(ob[o]),BM)] for o in range(NO))
        bad[3]=sum(40000*sum(Gi[min(b+d,BM)] for d in D)>wi(b,a)*Gi[min(b,BM)] for a,b,D in R)+(40000*8>wi(BM+4,1))
        # sign block, exact: A = L L^T + R in integers (unit 2^-48), smallest eigenvalue >= shift - ||R||_F
        d=np.zeros(NS)
        for a,b in zip(I,Jx):
            if a<NS<=b:d[a]+=U[b]/U[a]
        mg=24;sh=1e-3;worst=0.;nc=0;rho=1/np.cos(np.pi/mg)*(1+1e-13);sbA=np.array(sb);uns=2.0**23
        for p in range(mg//2):
            for q in range(mg//2):
                if (mg//2-1-p,mg//2-1-q)<(p,q):continue
                z=[rho*np.exp(1j*np.pi*(2*p+1)/mg),rho*np.exp(1j*np.pi*(2*q+1)/mg)];z=np.array([z[0],z[1],z[0].conjugate(),z[1].conjugate()])
                M=np.zeros((NS,NS),complex);np.add.at(M,(sbA[:,0],sbA[:,1]),-sbA[:,2]*z[sbA[:,3]]);M[np.arange(NS),np.arange(NS)]+=wt[:NS]-d-sh
                Q=np.block([[M.real,-M.imag],[M.imag,M.real]]);nc+=1
                try:C=np.linalg.cholesky(Q)
                except np.linalg.LinAlgError:bad[4]+=1;continue
                C=np.rint(C*uns);Rm=np.rint(Q*uns*uns)-C@C.T
                if Q.diagonal().max()*uns*uns*1.01>2.0**53:raise SystemExit('range')
                worst=max(worst,float(np.linalg.norm(Rm/uns**2)))
        good=sum(bad)==0 and worst<sh/2;allok&=good
        print('J %d/1000 g %d eta -%d/10000: E2-E0 >= %.4f failed rows: sign %d table %d next %d rest %d; corners %d failed %d, residual %.1e < %.0e  %s  %.0f s %.0f MB'%(j,g,e,eta+2*J*(1+g),bad[0],bad[1],bad[2],bad[3],nc,bad[4],worst,sh,'PROVED' if good else 'NOT PROVED',time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/UNIT),flush=True)
    print('RESULT',allok);return allok
if __name__=='__main__':
    sys.exit(0 if main(tuple(map(int,sys.argv[1].split(','))),[tuple(map(int,a.split(':'))) for a in sys.argv[2:]]) else 2)
