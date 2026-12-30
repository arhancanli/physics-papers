# tests_3.py: exact tests of Sections 5 to 8 on small systems (8 to 10 sites, exact diagonalisation): Lemma 4.7 for all rows with K <= 9; Lemma 5.1
# before its last estimate; (6.4); the bound a_0; and the complete flow of Sections 6 and 7 built hop by hop (both nets, all classes, starts, small sites, end):
# S(u) = flow times gradient of u, cost >= chi, and Lemma 7.2 with both parts (v_k = 1.25^k, exact probabilities of the events of Lemma 4.3).
# No part of the proof. Small systems test the algebra and the counting, not the size of the probabilities.
# usage: python3 -I tests_3.py             no violation may be found
#        python3 -I tests_3.py control     flows with a missing or wrong part: each must be refuted
import sys, itertools, math
import numpy as np
rng=np.random.default_rng(5); OUT=[]; BAD=0; CTL=''
def chk(name,ok,val=''):
    global BAD
    OUT.append((name,ok,val)); BAD+=not ok
# ---- all rows
def row(occ,K):      # occ: set of occupied places of tau+o_0 (contains 0, not K); yields (link, configuration before)
    ps=sorted(occ); s=set(occ); ends=ps[1:]+[K]; out=[]
    for p,q in sorted(zip(ps,ends),reverse=True):
        for i in range(p,q): out.append((i,frozenset(s))); assert i in s and i+1 not in s; s.remove(i); s.add(i+1)
    assert s==(set(occ)-{0})|{K}; return out
mu=lambda K:max(max(1,i)*max(1,K-1-i) for i in range(K)); meas=[]
for K in range(2,10):
    cnt={}
    for r in range(K):
        for c in itertools.combinations(range(1,K),r):
            for key in row(set(c)|{0},K): cnt[key]=cnt.get(key,0)+1
    ok=all(v<=max(1,i)*max(1,K-1-i) for (i,s),v in cnt.items()); meas.append(max(cnt.values())); chk('rows, K=%d'%K,ok,max(cnt.values()))
print('rows: largest number of tau, K = 2..9:',meas,'= mu_K:',meas==[mu(K) for K in range(2,10)])
class Sys:
    def __init__(S,shape,M,kind,rad,z0,lamz,field=0.):
        S.kind,S.M,S.shape=kind,M,shape; S.cells=list(itertools.product(*[range(k) for k in shape])); S.nc=len(S.cells); S.N=S.nc*M; S.id={c:i for i,c in enumerate(S.cells)}; dim=len(shape)
        vec=[v for v in itertools.product((-1,0,1),repeat=dim) if any(v)]
        S.face=[v for v in vec if sum(map(abs,v))==1]; S.step=S.face if kind=='S' else vec; S.shell=vec
        S.sh=lambda i,v:S.id[tuple((a+b)%k for a,b,k in zip(S.cells[i],v,shape))]
        S.nb=[sorted({S.sh(i,v) for v in S.step}) for i in range(S.nc)]
        cell=lambda x:x//M; N=S.N
        if kind=='S': J=[(x,y) for x in range(N) for y in range(x) if cell(x) in S.nb[cell(y)]]
        else:
            tot=N; J=[(x,y) for x in range(N) for y in range(x) if 0<min((x-y)%tot,(y-x)%tot)<=rad]      # ring of N sites, range rad
        S.J=J; deg=[sum(x in e for e in J) for x in range(N)]; S.z=max(deg); mus=2*S.z*z0; lam=lamz*S.z; S.lam=lam
        D=1<<N; S.D=D; st=np.arange(D); occ=((st[:,None]>>np.arange(N))&1); H=np.zeros((D,D)); f=field*rng.uniform(-1,1,N)*S.z
        dg=-occ@(mus+f)
        for x,y in J:
            dg+=2*(occ[:,x]-.5)*(occ[:,y]-.5); m=occ[:,x]!=occ[:,y]; H[st[m],st[m]^((1<<x)|(1<<y))]-=1
        for x in range(N): H[st,st^(1<<x)]-=lam
        H[st,st]+=dg; w,v=np.linalg.eigh(H); S.E=w[0]; p=v[:,0]; S.psi=np.abs(p); S.w,S.v=w,v; S.occ=occ; S.H=H
        S.dist=np.full((S.nc,S.nc),99); 
        for i in range(S.nc):
            S.dist[i,i]=0; q=[i]
            for a in q:
                for b in S.nb[a]:
                    if S.dist[i,b]==99: S.dist[i,b]=S.dist[i,a]+1; q.append(b)
        L=np.zeros((S.nc,)*2)
        S.bonds=[(i,j) for i in range(S.nc) for j in S.nb[i] if i<j]
        for i,j in S.bonds: L[i,i]+=1; L[j,j]+=1; L[i,j]-=1; L[j,i]-=1
        S.G=np.linalg.pinv(L)[:,0]
    def Yp(S,f):       # real part structure: (Y_f psi)/i
        st=np.arange(S.D); r=np.zeros(S.D)
        for x in range(S.N):
            if f[x]: r+=f[x]*np.where(S.occ[:,x]==1,1,-1)*S.psi[st^(1<<x)]
        return r
    def res(S,a,b): c=S.v.T@a; e=S.v.T@b; return float((c[1:]*e[1:]/(S.w[1:]-S.w[0])).sum())
    def path(S,a,b):   # fixed shortest path from a to b
        P=[b]
        while P[-1]!=a: P.append(min(c for c in S.nb[P[-1]] if S.dist[a,c]==S.dist[a,P[-1]]-1))
        return P[::-1]
def erase(P):
    out=[]
    for c in P:
        if c in out: out=out[:out.index(c)+1]
        else: out.append(c)
    return out
def flows(S,hole,kp,Lam,eta):
    N,M,D=S.N,S.M,S.D; psi=S.psi[::-1] if hole else S.psi       # complement = exchange of empty and occupied
    lamb=S.lam; F={}; SRC={}; COST4={}; FAM={}; BOND=[None]
    def add(cl,s,t,val):
        if s>t: s,t,val=t,s,-val
        d=F.setdefault(cl,{}); d[s,t]=d.get((s,t),0.)+val
    count={}; FL={}
    for tau in range(D):
        p2=psi[tau]**2; emp=[x for x in range(N) if not tau>>x&1]; g={x:psi[tau|1<<x]/psi[tau] for x in emp}
        gh={x:(min(v,Lam) if v>=eta*kp else 0.) for x,v in g.items()}
        W=[sum(gh.get(x,0.) for x in range(c*M,c*M+M))/M for c in range(S.nc)]; acc=[w>=kp for w in W]
        ch={x:(g[x]*max(0.,1-Lam*g[x]) if hole else min(g[x],Lam))/M for x in emp if x<M}; C=sum(ch.values())
        if C==0: continue
        if not any(acc):
            for x,qx in ch.items(): SRC[tau,x]=SRC.get((tau,x),0.)+p2*qx
            count['none']=count.get('none',0)+1; continue
        k=lambda c:[(x,gh[x]/(M*W[c])) for x in range(c*M,c*M+M) if gh.get(x,0.)>0]
        iso=[(not acc[c]) and all(acc[S.sh(c,v)] for v in S.shell) for c in range(S.nc)]; e1=(1,)+(0,)*(len(S.shape)-1)
        near=[c if acc[c] else min((d for d in range(S.nc) if acc[d]),key=lambda d:(S.dist[c,d],d)) for c in range(S.nc)]
        st=[S.sh(c,e1) if iso[c] and len(S.shape)>1 else near[c] for c in range(S.nc)]
        def hop(cl,Q,c,d):      # one hop
            if c==d: return
            assert acc[c] and acc[d] and d in S.nb[c]
            for a,ka in k(c):
                for b,kb in k(d): add(cl,tau|1<<a,tau|1<<b,p2*Q*ka*kb)
        def chain(cl,Q,P,start=None):    # a row that shifts
            K=len(P)-1
            if K==0: return
            assert len(set(P))==K+1 and all(P[i+1] in S.nb[P[i]] for i in range(K)) and acc[P[-1]]
            A=[(x,qx/Q) for x,qx in start.items()] if start else k(P[0])
            if not start: e=FAM.setdefault((cl,K),{}).setdefault((BOND[0],tuple(P)),[0.,0.]); e[0]+=p2*Q*Q; e[1]=max(e[1],Q*Q); FL.setdefault((cl,K),{})
            for a,ka in A:
                for b,kb in k(P[-1]):
                    mids=[range(c*M,c*M+M) for c in P[1:-1]]
                    for mid in itertools.product(*mids):
                        o=(a,)+mid+(b,); wt=M**-(K-1); val=p2*Q*ka*kb*wt; s=tau|1<<a; occ=[i for i in range(K) if s>>o[i]&1]; ends=occ[1:]+[K]
                        for pp,qq in sorted(zip(occ,ends),reverse=True):
                            for i in range(pp,qq):
                                s2=s^(1<<o[i])^(1<<o[i+1]); add(cl,s,s2,val); (None if start else FL[cl,K].__setitem__((min(s,s2),max(s,s2)),FL[cl,K].get((min(s,s2),max(s,s2)),0.)+(val if s<s2 else -val))); q_=val*val/wt/(psi[s]*psi[s2]); COST4[cl]=COST4.get(cl,0.)+q_; s=s2
                        assert s==tau|1<<b
        # start
        if acc[0]:
            for x,qx in ch.items():
                if gh.get(x,0.)==0.:
                    assert S.kind=='R' or qx<1e-13,'small site in case S'
                    if qx>0 and S.kind=='R' and CTL!='nosmall':
                        count['small']=count.get('small',0)+1
                        for b,kb in k(0): add('small',tau|1<<x,tau|1<<b,p2*qx*kb)
        else: chain('start%d'%S.dist[0,st[0]],C,S.path(0,st[0]),start=ch)
        for (i,j) in S.bonds:
            Q=C*(S.G[i]-S.G[j]); cl=None; BOND[0]=(i,j)
            if acc[i] and acc[j]: hop('L0',Q,i,j); cl='L0'
            elif len(S.shape)>1 and (iso[i] or iso[j]):
                y,o,sg=(i,j,1) if iso[i] else (j,i,-1); assert acc[o]; cl='T'; sg*=.5 if CTL=='halfT' else 1; v=[w for w in S.step if S.sh(y,w)==o][0]; e2=(0,1)+(0,)*(len(S.shape)-2)
                ad=lambda *t:tuple(map(sum,zip(*t))); neg=lambda t:tuple(-a for a in t)
                if v==e1: P=[e1]
                elif S.kind=='S': P=[e1,ad(e1,v),v] if v!=neg(e1) else [e1,ad(e1,e2),e2,ad(e2,neg(e1)),neg(e1)]
                else: P=[e1,v] if v[0]>=0 else [e1,(0,)+v[1:],v] if any(v[1:]) else [e1,e2,v]
                for a,b in zip(P,P[1:]): hop('T',sg*Q,S.sh(y,a),S.sh(y,b))
            else:
                r1,r2=(0 if acc[c] else S.dist[c,near[c]] for c in (i,j)); r=max(r1,r2); assert abs(r1-r2)<=1; done=False
                if r==1 and not acc[i] and not acc[j]:
                    ex=None
                    if S.kind=='S':
                        d=[w for w in S.step if S.sh(i,w)==j][0]
                        for w in S.step:
                            if sum(a*b for a,b in zip(w,d))==0 and acc[S.sh(i,w)] and acc[S.sh(j,w)]: ex=(S.sh(i,w),S.sh(j,w)); break
                    else:
                        cm=[c for c in S.nb[i] if c in S.nb[j] and acc[c]]; ex=(cm[0],cm[0]) if cm else None
                    if ex:
                        cl='C2'; chain('C2',Q,erase([near[i],i,ex[0]])); hop('D',Q,ex[0],ex[1]); chain('C2',Q,erase([ex[1],j,near[j]])); done=True
                if not done:
                    P=erase((S.path(i,near[i])[::-1] if not acc[i] else [i])+(S.path(j,near[j]) if not acc[j] else [j])); assert len(P)-1<=r1+r2+1
                    cl='C1' if r==1 and (acc[i] or acc[j]) else 'C3' if r==1 else 'Cr%d'%r; chain(cl,Q,P)
            count[cl]=count.get(cl,0)+1
        for c in range(S.nc):
            n=sum(s_==c for s_ in st)
            if n and CTL!='noend':
                for a,ka in k(c): SRC[tau,a]=SRC.get((tau,a),0.)+p2*C*n/S.nc*ka
    S.fam=(FAM,FL); return F,SRC,COST4,count,psi
def test(shape,M,kind,rad,z0,lamz,field,gam,Lam,eta):
    S=Sys(shape,M,kind,rad,z0,lamz,field); m2=[2*float((S.psi*S.psi[np.arange(S.D)^(1<<x)])[(np.arange(S.D)>>x&1)==0].sum()) for x in range(S.N)]; m=np.mean(m2)
    kp=gam*m; assert 1/Lam<eta*kp; Y0=S.Yp([1/M if x<M else 0 for x in range(S.N)]); chi=S.res(Y0,Y0); u=rng.normal(size=S.D); tot=0.; cost=0.; roots=0.; src=0.; allc={}; worst=0.; lhs=float((u*S.psi)@Y0); up=0.
    SR={}
    TF={}
    for hole in (0,) if CTL=='nohole' else (0,1):
        F,SRC,C4,count,psi=flows(S,hole,kp,Lam,eta); FAM,FL=S.fam
        # the Lemma on chains, both parts, with v_k = 1.25^k and the EXACT probabilities p_k in place of the bound 32D^2k^4 4^-k
        for (cl,K),idx in FAM.items():
            c=sum(v*v/(psi[a]*psi[b]) for (a,b),v in FL[cl,K].items()); nu=len(S.step); nn={}
            for (_,Pth) in idx:                                   # N of this family, from the indices that occur
                for a,b in zip(Pth,Pth[1:]): kx=(min(a,b),max(a,b)); nn[kx]=nn.get(kx,0)+1
            Nn=max(nn.values()); E1=sum(e[0] for e in idx.values()); S1=sum(e[1] for e in idx.values()); vk=lambda k:1.25**k
            if not hasattr(S,'pk'): S.pk={}
            def pk(k):
                if (hole,k) not in S.pk:
                    st=np.arange(S.D); best=0.
                    for x,y in S.J: m_=S.occ[:,x]!=S.occ[:,y]; o=st[m_]; best=max(best,float((psi[o]**2)[psi[o^((1<<x)|(1<<y))]<=psi[o]/vk(k)].sum()))
                    S.pk[hole,k]=best
                return S.pk[hole,k]
            for k0 in (1,3,6,10,16,30):
                sec=0.; k=k0
                while pk(k)>0: sec+=vk(k+1)**(2*(K-1))*pk(k)/vk(k); k+=1
                b1=Nn*mu(K)*K*vk(k0)**(K-1)*E1/(M*M*kp*kp); b2=Nn*mu(K)*K*K*mu(K)*S1*sec/(M*M*kp**4); chk('chains, both parts',c<=(b1+b2)*(1+1e-9),c/(b1+b2)); chk('chains, second part larger' if b2>b1 else 'chains, first part larger',True,c/(b1+b2))
        uu=u[::-1] if hole else u; sg=-1 if hole else 1     # hole net: S(u) contains u(s)-u(s-x)
        for cl,d in F.items():
            c=0.
            for (s,t),val in d.items():
                tot+=sg*val*(uu[s]-uu[t]); c+=val*val/(psi[s]*psi[t])
                a,b=(S.D-1-s,S.D-1-t) if hole else (s,t); a,b,vv=(a,b,sg*val) if a<b else (b,a,-sg*val); TF[a,b]=TF.get((a,b),0.)+vv
            roots+=math.sqrt(c)
            if cl in C4 and c>0: worst=max(worst,c/C4[cl]); allc[cl]=max(allc.get(cl,0),c/C4[cl])     # must be <= N mu_K (checked against the numbers of the text)
        for (tau,x),val in SRC.items():
            a,b=(S.D-1-(tau|1<<x),S.D-1-tau) if hole else (tau|1<<x,tau); val*=sg; tot+=val*(uu[tau|1<<x]-uu[tau]); key=(a,b) if a>b else (b,a); SR[key]=SR.get(key,0.)+(val if (a>b) else -val)
        for cl,n in count.items(): allc[('h' if hole else 'p')+cl]=n
    P=S.psi; hopc=sum(v*v/(P[a]*P[b]) for (a,b),v in TF.items()); srcc=sum(v*v/(S.lam*P[a]*P[b]) for (a,b),v in SR.items())
    chk('S(u) = flow.grad u %s'%((shape,M,kind),),abs(tot-lhs)<1e-10*(1+abs(lhs)),(tot,lhs)); chk('chi <= cost',chi<=(hopc+srcc)*(1+1e-10),chi/(hopc+srcc)); chk('hop cost <= (sum of roots)^2',hopc<=roots**2*(1+1e-10),hopc/roots**2)
    # t_A^2 <= chi E(k) for all sets of at most 3 cells, second measure, a_0 (equivalent sites)
    if field==0.:
        st=np.arange(S.D); ze=float((S.psi**2*(2*S.occ[:,0]-1)).sum()); Yc=[S.Yp([1/M if c*M<=x<c*M+M else 0 for x in range(S.N)]) for c in range(S.nc)]; deg=S.z
        for n in (1,2,3):
            for A in itertools.combinations(range(S.nc),n):
                va=sum(Yc[c] for c in A)/n; tA=float(va@va); kY=sum(Yc[S.id[tuple((a-b)%k for a,b,k in zip(S.cells[p],S.cells[q],S.shape))]] for p in A for q in A)/n**2
                Ek=float(kY@(S.H@kY)-S.E*(kY@kY)); chk('t_A^2 <= chi E(k)',tA**2<=chi*Ek*(1+1e-9),tA**2/(chi*Ek))
        g=np.where(S.occ==0,S.psi[st[:,None]^(1<<np.arange(S.N))]/S.psi[:,None],0.); Wc=np.stack([g[:,c*M:c*M+M].mean(1) for c in range(S.nc)],1); p2=S.psi**2
        for y in range(1,S.nc):
            cov=float((p2*Wc[:,0]*Wc[:,y]).sum())-m*m/4; chk('covariance >= 0',cov>=-1e-13,cov)
            for w in np.quantile(Wc[:,y],(.1,.2,.4,.6)):
                B=Wc[:,y]<w; chk('second measure',float((p2*Wc[:,0]**2)[B].sum())<=p2[B].sum()+1e-13)
            eps=max(float((p2*(2*Wc[:,c]/m-1)**2).sum()) for c in (0,y))
            for g1 in (.2,.3,.4):
                u=2*g1-1; k_=.05; Pf=lambda w:p2[Wc[:,y]<w*m].sum(); C2=((1+u)**-2-1+2*u)/u**2; rho=max(2,abs(3*u+2*u*u)/(1+u)**2); ws=np.linspace(k_,g1,400)
                a0=1+eps*(C2+(1+u)**-2)+2*math.sqrt(eps*(rho**2*eps+9*Pf(g1)))+(Pf(g1)/g1**2+sum(Pf(b)*(a**-2-b**-2) for a,b in zip(ws,ws[1:])))/m**2
                ex=float((p2*Wc[:,0]**2/np.maximum(Wc[:,y],1e-30)**2)[Wc[:,y]>=k_*m].sum()); chk('bound a_0',ex<=a0*(1+1e-9),ex/a0)
    for cl,b in (('C1',4*(len(S.step)-1)),('C2',2*1360 if kind=='R' else 96),('C3',3*len(S.step)**2*2)):
        if cl in allc: chk('chains, number of uses '+cl,allc[cl]<=b*(1+1e-9),(allc[cl],b))
    return S,chi,chi/(hopc+srcc),abs(tot-lhs),allc
RUNS=[((3,3),1,'S',0,-.3,.05,0.,.7,40.,.1),((3,3),1,'S',0,-.5,.02,0.,.85,60.,.1),((3,3),1,'S',0,0.,.3,0.,.95,40.,.1),((3,3),1,'S',0,-.3,.02,0.,1.05,60.,.1),((4,),2,'S',0,-.3,.05,0.,.8,40.,.1),((5,),2,'S',0,-.4,.03,0.,.9,40.,.1),((5,),2,'S',0,-.4,.03,0.,1.1,6.,.6),((4,),2,'S',0,-.3,.05,0.,.8,5.,.5),
      ((5,),2,'R',3,-.3,.05,.0,.8,40.,.1),((5,),2,'R',4,-.4,.03,.3,.8,5.,.9),((4,),2,'R',3,-.2,.05,.5,.9,5.,.9),((3,),3,'R',4,-.2,.05,.6,.7,6.,.9),((5,),2,'R',3,-.5,.02,.4,1.0,12.,.6),((5,),2,'R',3,.4,.02,.4,1.0,12.,.6),((3,),3,'R',4,-.2,.03,1.6,.6,30.,.95),((4,),2,'R',3,0.,.03,2.5,.4,30.,.95),((5,),2,'R',3,-.1,.03,2.,.5,30.,.95)]
def whole(show):
    global rng,OUT
    rng=np.random.default_rng(5); OUT=[]
    for x in RUNS:
        S,chi,q,err,al=test(*x)
        if show: print(x,'chi/cost %.3f'%q,'identity below 1e-12' if err<1e-12 else 'IDENTITY FAILS',{k:v for k,v in sorted(al.items()) if not isinstance(v,float)},flush=True)
    return [o for o in OUT if not o[1]]
if __name__=='__main__':
    if len(sys.argv)>1 and sys.argv[1]=='control':
        found={}
        for CTL in ('nohole','nosmall','noend','halfT'): found[CTL]=len(whole(False)); print('control',CTL,': violations found:',found[CTL],flush=True)
        print('RESULT CONTROLS REFUTED' if all(found.values()) else 'RESULT BAD: a control was not refuted')
    else:
        first=[o for o in OUT if not o[1]]; f=first+whole(True)
        for nm in ('chains, both parts','chains, second part larger','chains, first part larger','chi <= cost','hop cost <= (sum of roots)^2','t_A^2 <= chi E(k)','bound a_0'): print(nm,': largest quotient %.3f'%max(o[2] for o in OUT if o[0]==nm),'in',sum(o[0]==nm for o in OUT),'cases')
        print('checks:',len(OUT)+8,'violations:',len(f)); print('RESULT PASS' if not f else 'RESULT BAD')
