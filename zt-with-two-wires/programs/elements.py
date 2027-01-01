"""Independent check by finite elements (bilinear, 2x2 Gauss points, full tensors, full energy balance). T_c = 1, sigma and kappa of order 1."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, resource, sys, time
GP=np.array([(a,b) for a in (.5-.5/3**.5,.5+.5/3**.5) for b in (.5-.5/3**.5,.5+.5/3**.5)])
class Body:
    def __init__(s,nx,ny,h,sig,See,kap,ex=None):
        """sig,See,kap: (nx,ny,2,2) at T=1; ex: (nx,ny,3) exponents in T"""
        s.nx,s.ny,s.h=nx,ny,h; n=(nx+1)*(ny+1); s.n=n; id=np.arange(n).reshape(nx+1,ny+1); s.id=id
        s.el=np.stack([id[:-1,:-1],id[1:,:-1],id[1:,1:],id[:-1,1:]],-1).reshape(-1,4)
        s.N=np.array([[(1-x)*(1-y),x*(1-y),x*y,(1-x)*y] for x,y in GP]); s.B=np.array([[[-(1-y),1-y,y,-y],[-(1-x),-x,x,1-x]] for x,y in GP])/h; s.w=h*h/4
        f=lambda a:a.reshape(-1,2,2); s.s0,s.S0,s.k0=f(sig),f(See),f(kap); s.ex=np.zeros((nx*ny,3)) if ex is None else ex.reshape(-1,3); s.lam=1.
    def coef(s,T):
        t=T[s.el]@s.N.T; p=lambda j:(t**s.ex[:,j:j+1])[...,None,None]; return t,s.s0[:,None]*p(0),s.S0[:,None]*p(1),s.k0[:,None]*p(2)
    def asm(s,M): return np.einsum('gai,egab,gbj->eij',s.B,M,s.B)*s.w
    def mat(s,K): i=np.repeat(s.el,4,1).ravel(); j=np.tile(s.el,(1,4)).ravel(); return sp.csr_matrix((K.ravel(),(i,j)),shape=(s.n,s.n))
    def fast(s,T):                                     # resistance between the blocks with the temperatures frozen
        A=s.mat(s.asm(s.coef(T)[1])); L,Rr=s.id[0],s.id[-1]; f=np.zeros(s.n); f[L]=1; fr=np.setdiff1d(np.arange(s.n),np.r_[L,Rr]); f[fr]=sl.spsolve(A[fr][:,fr].tocsc(),-(A@f)[fr]); return 1/(f@(A@f)),f
    def zloc(s,T):
        t,sg,S,k=s.coef(T); M=np.einsum('egba,egbc,egcd->egad',S,sg,S)*t[...,None,None]; return np.linalg.eigvals(np.linalg.solve(k,M)).real.max(-1)
    def run(s,Th,Tc,I=0.,hs=None,Ta=None,it=60):
        """blocks at Th, Tc; current I enters at the hot block; hs: loss coefficient on side nodes (nx+1,) both sides; Ta surroundings"""
        n,L,Rr,id=s.n,s.id[0],s.id[-1],s.id; T=np.repeat(np.linspace(Th,Tc,s.nx+1),s.ny+1); f=np.zeros(n); lo=np.zeros(n)
        if hs is not None:
            for c in (0,-1): lo[id[:,c]]+=hs*s.h*np.r_[.5,np.ones(s.nx-1),.5]
        fr=np.setdiff1d(np.arange(n),np.r_[L,Rr]); Q=sp.csr_matrix((np.ones(len(fr)+len(L)),(np.r_[fr,L],np.r_[np.arange(len(fr)),np.full(len(L),len(fr))])),shape=(n,len(fr)+1))   # hot block: one potential
        for k in range(it):
            t,sg,S,kp=s.coef(T); pf=(f[s.el]@s.N.T)[...,None,None]; X=sg@S; Pi=s.lam*t[...,None,None]*np.swapaxes(S,-1,-2)+pf*np.eye(2)
            A,Bm,C,D=[s.mat(s.asm(m)) for m in (sg,X,Pi@sg,Pi@X+kp)]; D=D+sp.diags(lo)
            g=np.zeros(n); g[L]=Th; g[Rr]=Tc; b1=-(Q.T@(Bm@g)); b1[-1]+=I; b2=(lo*Ta if hs is not None else np.zeros(n))-D@g
            M=sp.bmat([[Q.T@A@Q,Q.T@Bm[:,fr]],[C[fr]@Q,D[fr][:,fr]]]).tocsc(); x=sl.spsolve(M,np.r_[b1,b2[fr]]); m=len(fr)+1; fn=Q@x[:m]; Tn=g.copy(); Tn[fr]=x[m:]
            e=max(abs(fn-f).max(),abs(Tn-T).max()); f,T=fn,Tn
            if e<1e-12: break
        t,sg,S,kp=s.coef(T); pf=(f[s.el]@s.N.T)[...,None,None]; Pi=s.lam*t[...,None,None]*np.swapaxes(S,-1,-2)+pf*np.eye(2); F=s.mat(s.asm(Pi@sg))@f+s.mat(s.asm(Pi@sg@S+kp))@T
        side=lo*(T-Ta) if hs is not None else np.zeros(n); o=dict(V=f[L[0]],P=(F+side)[L].sum()-f[L[0]]*I,Qc=-(F+side)[Rr].sum(),out=side[side>0].sum(),inn=-side[side<0].sum(),T=T,err=e,Tm=T.max()); return o
def eye(a): return a[...,None,None]*np.eye(2)
def rnd(rng,nx=10,ny=5,sub=3,z=None,ten=True,ex=2.):
    def spd(w): a=rng.normal(0,w,(nx,ny,2,2)); a=(a+np.swapaxes(a,-1,-2))/2; v,U=np.linalg.eigh(a); return (U*np.exp(v)[...,None,:])@np.swapaxes(U,-1,-2)
    w=rng.choice([.3,1.]); sg=spd(w) if ten else eye(np.exp(rng.normal(0,w,(nx,ny)))); kp=.7*spd(.3 if ten else 0.)+.3*sg
    S=eye(1+rng.uniform(-.5,.5,(nx,ny))*rng.choice([.2,1.])) ; S=S*rng.choice([.5,1.,1.5]); 
    if rng.random()<.3: S=S*rng.choice([-1,1],(nx,ny),p=[.3,.7])[...,None,None]
    if ten: S=S+rng.normal(0,.15,(nx,ny,2,2))
    if rng.random()<.5: q=rng.choice([3.,10.,30.]); sg[0]/=q; kp[0]/=q**.3
    e=rng.uniform(-ex,ex,(nx,ny,3)); up=lambda a:np.repeat(np.repeat(a,sub,0),sub,1); return Body(nx*sub,ny*sub,1/sub,up(sg),up(S),up(kp),up(e))
def val(o,dT,R,Tc=1.,P=None): return Tc*o['V']**2/((o['P'] if P is None else P)*dT*R)
if __name__=='__main__':
    t0=time.time(); ok=True; rng=np.random.default_rng(20270101); U=np.ones((30,15)); un=Body(30,15,1/3,eye(U),eye(U),eye(U))
    rows={}
    def put(k,v): rows.setdefault(k,[]).append(v)
    def solve_leak(b,Th,Ta,share,key,prof,base,hi=5.):     # loss coefficient so that key/base = share
        lo=0.
        for _ in range(16):
            m=(lo+hi)/2; o=b.run(Th,1.,hs=m*prof,Ta=Ta); lo,hi=(m,hi) if o[key]/o[base]<share else (lo,m)
        return o
    full=np.ones(31); hot=np.zeros(31); hot[:2]=1; cold=np.zeros(31); cold[-2]=1; bodies=[un]+[rnd(rng,ten=i%2==0) for i in range(50)]
    for Th in (1.05,1.6):
        bad=0; hotter=0
        for i,b in enumerate(bodies):
            o=b.run(Th,1.); R,_=b.fast(o['T']); z=b.zloc(o['T']).max(); f=z*max(1,o['Tm']/Th); d=Th-1; bad+=o['err']>1e-9; hotter+=o['Tm']>Th*(1+1e-9); k='uniform' if i==0 else 'random'
            put((Th,k,'0 rule'),val(o,d,R)/f); put((Th,k,'0 raw'),val(o,d,R)); put((Th,k,'0 energy balance'),abs(o['P']/o['Qc']-1))
            Tm=(Th+1)/2; R0,_=b.fast(np.full(b.n,Tm)); put((Th,k,'5 R at dT=0 over fast R, smallest'),-R0/R); lc=np.abs(b.ex[:,0]).max(); put((Th,k,'5 same, over its limit'),(R/R0)/((Th/Tm)**lc if lc else 1))
            q=1e-3*max(abs(o['V']),.01)/R; s=(b.run(Th,1.,q)['V']-b.run(Th,1.,-q)['V'])/2/q; put((Th,k,'6 slope of V(I) under dT over fast R, smallest'),-s/R)
            q=1e-3/R0; s=(b.run(Tm,Tm,q)['V']-b.run(Tm,Tm,-q)['V'])/2/q; put((Th,k,'7 slow R at dT=0 over fast R, smallest'),-s/R0); put((Th,k,'7 slow over fast R, over 1+zmax'),s/R0/(1+b.zloc(np.full(b.n,Tm)).max()))
            if i<=6:
                for nm,pr in (('whole side',full),('beside the heater',hot)):
                    a=solve_leak(b,Th,1.,.05,'out',pr,'P'); R1,_=b.fast(a['T']); f1=b.zloc(a['T']).max()*max(1,a['Tm']/Th)
                    put((Th,k,'1 heat lost 5%%, %s, P at heater'%nm),val(a,d,R1)/f1); put((Th,k,'2 same, P read at the sink, limit 1.0526'),val(a,d,R1,P=a['Qc'])/f1); put((Th,k,'1b lost 5%%, %s: value over value without loss'%nm),val(a,d,R1)/val(o,d,R))
                    a=solve_leak(b,Th,Th,.05,'inn',pr,'P'); R1,_=b.fast(a['T']); f1=b.zloc(a['T']).max()*max(1,a['Tm']/Th); put((Th,k,'3 heat in from outside 5%%, %s, limit 1.05'%nm),val(a,d,R1)/f1)
                top=b.id[:,-1]; dr=o['T'][top[1]]-1; put((Th,k,'4 hot thermometer on the sample 1/30 from the block'),val(o,d,R)*d/dr/f)
        print('T_h/T_c %.2f: not converged %d, a place hotter than the heater in %d of 51'%(Th,bad,hotter))
        for key in sorted(x for x in rows if x[0]==Th): v=rows[key]; print('   %-8s %-62s %3d cases, largest %.4f'%(key[1],key[2],len(v),max(v)) if max(v)>=0 else '   %-8s %-62s %3d cases, smallest %.4f'%(key[1],key[2],len(v),-max(v)))
        ok&=bad==0 and max(rows[(Th,'random','0 rule')])<1+1e-6 and abs(rows[(Th,'uniform','0 raw')][0]-1)<1e-9   # constant coefficients: the value is z T_c = 1 exactly
    print('seconds %.0f peak MB %d'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); sys.stdout.flush()
    for m in (4,8):                                    # the seam
        h=1/m; X,Y=np.meshgrid((np.arange(10*m)+.5)*h,(np.arange(5*m)+.5)*h,indexing='ij'); ins=(X>2)&(X<8)&(Y>3.5); out=[]
        for w in (.5,1.):
            se=(X>2-w)&(X<8+w)&(Y>3.5-w)&~ins; sg=np.where(se,.1,1.); b=Body(10*m,5*m,h,eye(sg),eye(np.ones_like(sg)),eye(.7+.3*sg)); o=b.run(1.0001,1.); R,f=b.fast(o['T']); top=b.id[:,-1]; xs=np.arange(10*m+1)*h
            pr=lambda y,x0:y[top[abs(xs-x0)<=.25+1e-9]].mean(); t4=pr(o['T'],3.5)-pr(o['T'],6.5); r4=pr(f,3.5)-pr(f,6.5); out+=[t4/(o['P']*r4*R),val(o,1e-4,R)]     # S=1: (v/t)^2=1, J=1/R
        print('seam ten times worse, mesh 1/%d: width .5 usual %.3f two-wire %.3f; width 1 usual %.3f two-wire %.3f'%(m,*out)); ok&=out[0]>1.2 and out[2]>1.3 and out[1]<1 and out[3]<1
    hm=lambda m2:np.sinh(m2**.5)/m2**.5
    lg=Body(40,1,1/40,*(eye(np.ones((40,1))) for _ in range(3))); T3=1.002
    for m2 in (.0735,1.39): a=lg.run(T3,1.,hs=np.full(41,m2/80*40/40/1.*1.),Ta=1.); print('uniform leg m^2 about %.3f: lost share %.3f, value with P at the sink %.4f, with P at the heater %.4f'%(m2,a['out']/a['P'],val(a,T3-1,lg.fast(a['T'])[0],P=a['Qc']),val(a,T3-1,lg.fast(a['T'])[0])))
    for nm,pr,ta,key in (('lost beside the sink, P read at the sink, limit 1.0526',cold,1.,'out'),('in from outside beside the heater, limit 1.05',hot,1.002,'inn')):   # are the limits reached?
        a=solve_leak(un,1.002,ta,.05,key,pr,'P',100. if key=='out' else 5.); v=val(a,.002,un.fast(a['T'])[0],P=a['Qc'] if key=='out' else None); print('uniform bar, dT/T .002, 5%% of the heat %s: %.4f'%(nm,v)); ok&=v>1.04 and v<1.0527
    for e1,e2 in ((3.,-3.),(3.,3.)):                    # resistance read at dT=0 in an uneven leg, and the mean over both directions of heat
        ex=np.zeros((20,1,3)); ex[:10,0,0]=-e1; ex[10:,0,0]=-e2; o1=np.ones((20,1)); S=eye(o1); v=[]
        for g in (ex,ex[::-1]):
            b=Body(20,1,1/20,eye(o1),S,eye(o1),g); o=b.run(1.05,1.); R=b.fast(o['T'])[0]; R0=b.fast(np.full(b.n,1.025))[0]; v.append(R/R0)
        print('resistivity exponents %+.0f (hot half), %+.0f: fast R under dT/T=.05 over R at dT=0: %.4f, turned round %.4f, mean %.4f'%(e1,e2,*v,sum(v)/2))
    for Th in (1.05,2.):                            # slope of V(I) while dT stays on: worst layered leg
        g=np.random.default_rng(5); best=9; n=12; lim=dict(z=0)
        def leg(p): return Body(n,1,1/n,eye(np.exp(p[0])[:,None]),eye(p[1][:,None]),eye(np.exp(p[2])[:,None]),np.stack([p[3],p[4],p[5]],-1)[:,None,:])
        def q(p):
            try:
                b=leg(p); o=b.run(Th,1.,it=60)
                if o['err']>1e-9 or b.zloc(o['T']).max()>2: return 9.
                R,_=b.fast(o['T']); i=3e-3/R; u,w=b.run(Th,1.,i,it=60),b.run(Th,1.,-i,it=60); return 9. if max(u['err'],w['err'])>1e-9 else (u['V']-w['V'])/2/i/R
            except Exception: return 9.
        for st in range(2):
            sg=(-1)**st; p=[np.zeros(n),.55+sg*.05*np.linspace(-1,1,n),np.zeros(n),np.zeros(n),np.full(n,1. if st<2 else -1.),np.zeros(n)]; c=q(p)
            for k in range(60):
                r=[a+g.normal(0,w,n)*(g.random(n)<.4) for a,w in zip(p,(.1,.05,.1,.3,.3,.3))]; r[3:]=[np.clip(a,-2,2) for a in r[3:]]; d=q(r)
                if d<c: p,c=r,d
            best=min(best,c)
        print('T_h/T_c %.2f: slope of V(I) under running dT, worst layered leg found with zT<=2 and exponents within 2: %.4f of the fast R'%(Th,best)); sys.stdout.flush()
    # controls that must fail: resistance with a shorted seam, heat coefficient against Onsager symmetry
    a=solve_leak(un,1.002,1.,.05,'out',cold,'P',100.); c1=val(a,.002,un.fast(a['T'])[0],P=a['Qc']); s=np.ones((20,10)); s[9:11]=.01; b=Body(20,10,.1,eye(s),eye(np.ones_like(s)),eye(np.ones_like(s))); o=b.run(1.001,1.); s2=Body(20,10,.1,eye(np.where(s<1,1e3,1.)),eye(s),eye(s)); c2=val(o,.001,s2.fast(o['T'])[0])
    s=np.ones((12,10)); S=np.where(np.arange(10)<5,3.,0.)*np.ones((12,1)); b=Body(12,10,.1,eye(s),eye(S),eye(np.ones_like(s))); b.lam=-1.; o=b.run(1.001,1.); c3=val(o,.001,b.fast(o['T'])[0])/b.zloc(o['T']).max(); c3=o['P']/1.
    print('controls: sink heat %.4f, shorted seam %.3f, Onsager symmetry broken: heater power %.4f (negative: no bound)'%(c1,c2,c3)); ok&=c1>1.04 and c2>1 and c3<0
    print('seconds %.0f peak MB %d'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print('elements.py','PASSED' if ok else 'FAILED')
