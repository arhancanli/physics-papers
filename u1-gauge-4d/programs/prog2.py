#!/usr/bin/env python3
"""Program 2, written separately from program 1.  usage: prog2.py CERT.json | villain B | perimeter BETA B     (exit 0: accepted, 1: refused)
40-digit special functions, q on a fine grid with a bound for q'', all plaquettes with entries up to 9 checked one by one with the function phi itself,
permanents by a recursion over transport matrices, walks in momentum space (areas_mom), generating functions on a circle."""
import json,sys,os,itertools,functools
from fractions import Fraction as Q
import numpy as np, mpmath as mp
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from areas_mom import areas
mp.mp.dps=40; L=100; TINY=1e-11
class Refused(Exception): pass
def check(ok,text):
    if not ok: raise Refused(text)
mpq=lambda x: mp.mpf(Q(x).numerator)/Q(x).denominator
def kernel(beta,u,w,N=60,G=100001):
    bt=mpq(beta); co=np.array([float(2*mp.fsum(b*mp.exp(-a*n*n/2) for a,b in zip(u,w))*mp.besseli(0,bt)/mp.besseli(n,bt)) for n in range(1,N+1)])
    check(co[-1]<1e-14 and co[-1]<=.5*co[-2],'(Q) tail of the series'); x=2*np.cos(np.linspace(0,np.pi,G)); b1=np.zeros(G); b2=np.zeros(G)
    for c in co[::-1]: b1,b2=c+x*b1-b2,b1
    q=1+x/2*b1-b2; n=np.arange(1,N+1); low=q.min()-(n*n*co).sum()*(np.pi/(G-1))**2/8-1e-10; i=q.argmin()
    check(low>0,'(Q) q is not positive: minimum %.2e at t = %.4f'%(q.min(),np.pi*i/(G-1))); print('(Q) minimum of q on the grid %.3e, everywhere at least %.3e'%(q.min(),low))
def transport(ins,outs,T):
    """sum over all matchings of incoming with outgoing units, weight T for a corner and 1 for a straight passage"""
    outs=tuple(outs)
    @functools.lru_cache(None)
    def go(i,cap):
        if i==len(ins): return 1.
        l,r=ins[i]
        def fill(j,rem,cp,wt):
            if j==len(outs): return wt*go(i+1,cp) if rem==0 else 0.
            s=0.
            for x in range(min(rem,cp[j])+1):
                s+=fill(j+1,rem-x,cp[:j]+(cp[j]-x,)+cp[j+1:],wt*(1. if outs[j][0]//2==l//2 else T)**x*float(mp.binomial(rem,x))*float(mp.ff(cp[j],x)))
            return s
        return fill(0,r,cap,1.)
    return go(0,tuple(r for _,r in outs))
def vertex_test(alpha,al,l,D,E,P0,C1,M=9):
    """alpha=B0-6al ; D,E 4x4 arrays indexed by classes 0..3"""
    st=np.array([(x,y) for x in range(-M,M+1) for y in range(-M,x+1)]); m=len(st); net=st.sum(1); lf=np.array([float(mp.loggamma(z+1)) for z in range(2000)]); T=float(mp.exp(C1)); num=0; worst=9e9; exact=0
    kk,ll=np.meshgrid(np.arange(m),np.arange(m),indexing='ij'); up=kk<=ll; kk,ll=kk[up],ll[up]; order=np.argsort(net[kk]+net[ll],kind='stable'); kk,ll=kk[order],ll[order]; sums=(net[kk]+net[ll]); 
    pairs=[(i,j) for i in range(8) for j in range(i+1,8) if i//2!=j//2]; lc=np.array([l[min(r,3)] for r in range(M+1)])
    for i in range(m):
        blocks=[]
        for j in range(i,m):
            a,b=np.searchsorted(sums,[-net[i]-net[j],-net[i]-net[j]+1]); k=kk[a:b]; q=ll[a:b]; z=k>=j
            if z.any(): k=k[z]; blocks.append(np.concatenate([np.broadcast_to(st[i],(len(k),2)),np.broadcast_to(st[j],(len(k),2)),st[k],st[q[z]]],1))
        if not blocks: continue
        o=np.concatenate(blocks); o=o[(o!=0).any(1)]
        if not len(o): continue
        r=abs(o); cl=np.minimum(r,3); v=(.5*(alpha*r*r+6*lc[r]-P0*r-lf[r])).sum(1)-al/2*((o[:,::2]+o[:,1::2])**2).sum(1)
        for x,y in pairs: s=o[:,x]*o[:,y]; v+=np.where(s<0,D[cl[:,x],cl[:,y]],0)-np.where(s>0,E[cl[:,x],cl[:,y]],0)
        k=r.sum(1)//2; w=v+lf[k]; num+=len(o); hard=np.where(w<.05)[0]; soft=w[w>=.05]
        if len(soft): worst=min(worst,soft.min())
        for z in hard:
            f=o[z]; ins=[(c,int(-f[c])) for c in range(8) if f[c]<0]; outs=[(c,int(f[c])) for c in range(8) if f[c]>0]; val=v[z]+np.log(transport(ins,outs,T))
            if k[z]==1: check(abs(val)<1e-9,'(V) single passage'); continue
            exact+=1; worst=min(worst,val); check(val>1e-9,'(V) fails at the vertex %s, slack %.2e'%(f.tolist(),val))
    # larger flows, sorted by the larger flow x>M of one axis; other axes: best value for a given number of units
    Z=70; em=24*max(0.,max(E[i,j]-(l[i]+l[j])/2 for i in (1,2,3) for j in (1,2,3))); check(D.min()>=0 and E.min()>=0,'(V) signs')
    h=lambda x:.5*(alpha*x*x-P0*x-lf[x]); xs=np.arange(Z+1); H=h(xs)[:,None]+h(xs)[None,:]-al/2*(xs[:,None]+xs[None,:])**2; tt=xs[:,None]+xs[None,:]
    best=np.array([H[tt==t].min() for t in range(2*Z+1)]); one=np.array([np.where(np.maximum(xs[:,None],xs[None,:])>M,H,1e9)[tt==t].min() for t in range(2*Z+1)]); tot=one
    for _ in range(3): tot=np.array([min(tot[max(0,t-2*Z):t+1][::-1][:2*Z+1]+best[:len(tot[max(0,t-2*Z):t+1])]) if t<len(tot) else np.min(tot[t-2*Z:][::-1]+best[t-len(tot)+1:]) for t in range(len(tot)+2*Z)])
    big=(tot+lf[(np.arange(len(tot))+1)//2])[2*M+2:].min()-em; dl=alpha-2*al; check(big>0,'(V) large flows: %.3f'%big); check(dl>0 and Z>P0/dl and .5*(dl*Z*Z-P0*Z)-7*P0*P0/(8*dl)>em,'(V) flows above %d'%Z)
    print('(V) %d vertices up to flow %d, smallest slack %.3e (%d permanents); beyond: %.3f'%(num,M,worst,exact,big))
class Gas:
    def __init__(s,T,p,area=True,scale=1.):
        s.A,s.C,s.S=areas(T,L,moments=area); s.C=s.C*scale; s.g=1+6*T; s.q=p*s.g; i=np.arange(L+1.); on=(i>3)&(i%2==0); s.i=i; s.w=np.where(on,s.C/s.g**i+TINY/s.g,0); s.a=np.where(on,s.A/s.g**i+TINY*i*i/s.g,0)
        # self-test: C_4=48 T^4
        check(abs(s.C[4]-48*T**4)<1e-8*T**4,'closed walks of length 4 have weight %.6f, but 48 tau^4 = %.6f'%(s.C[4],48*T**4)); s.T=s.S/s.g**L*(1+1e-9)
    def G(s,y):       # 1+W at the point y (real y>0), including the tail
        x=s.q*y; return 9e9 if x>=1 else 1+np.dot(s.w,x**s.i)*(1+1e-12)+s.T*x**(L+2)/(1-x*x)
    def solve(s,z=1.):  # least grid point V in [1,1.3] with G(zV)<=V, refined by bisection
        v=np.linspace(1,1.3,3001); k=next((j for j,x in enumerate(v) if s.G(z*x)<=x),None)
        if k is None: return None
        lo,hi=v[max(k-1,0)],v[k]
        for _ in range(60):
            c=(lo+hi)/2
            if s.G(z*c)<=c: hi=c
            else: lo=c
        return hi
    def area_sum(s):
        V=s.solve(); check(V is not None,'no solution V of V = 1+W(V); growth %.4f'%s.q); check(s.solve(1.0004) is not None,'radius of convergence'); x=s.q*V; n=np.arange(L+2,40001,2.)
        return V,np.dot(s.a[4:]/s.i[4:],x**s.i[4:])*(1+1e-12)+s.T*np.sum(n**3*x**n)/1536*(1+1e-9)+1e-12
def one_loop(alpha,al,l,D,E,P0,C1): vertex_test(alpha,al,l,D,E,P0,C1); return float(mp.exp(C1))*(1+1e-14),float(mp.exp(-P0))*(1+1e-14)
def massless(name,scale):
    c=json.load(open(name)); a=mpq(c['a']); u=[mpq(x) for x in c['u']]; w=[mpq(x) for x in c['eta']]; check(sum(Q(x) for x in c['eta'])==1 and all(Q(x)>0 for x in c['eta']+c['u']),'weights'); m=max(u); check(8*a*m<1,'8 a u_max'); print('beta = %s, a = %s, largest u = %s'%(c['beta'],c['a'],mp.nstr(m,6)))
    kernel(c['beta'],u,w); l=np.array([0.]+[float(Q(x)) for x in c['l']]); D=np.zeros((4,4)); E=np.zeros((4,4))
    for k,v in c['d'].items(): D[int(k[0]),int(k[1])]=D[int(k[1]),int(k[0])]=float(Q(v))
    for k,v in c['e'].items(): E[int(k[0]),int(k[1])]=E[int(k[1]),int(k[0])]=float(Q(v))
    k=2*mp.pi**2*a*a; B0=4*mp.pi**2*a; al=2*k*m; al_=float(al); uf=np.array([float(x) for x in u]); wf=np.array([float(x) for x in w]); kf=float(k)
    # (P) in its original form: phi(S)=log E exp(k S u) <= sum (al r^2-l) + sum_coh (al rr'-d) - sum_inc (al rr'-e), entries up to 9
    N=9; ph=np.log(np.exp(kf*np.outer(np.arange(16*N*N+1),uf-uf.max()))@wf)+kf*uf.max()*np.arange(16*N*N+1); g=np.arange(-N,N+1); worst=9e9; cnt=0; c2,c3,c4=np.meshgrid(g,g,g,indexing='ij')
    lc=l[np.minimum(np.arange(N+1),3)]
    for c1 in range(0,N+1):
        cs=[np.full_like(c2,c1),c2,c3,c4]; S=0; R=0.
        for i in range(4):
            x,y=cs[i],cs[(i+1)%4]; r,t=abs(x),abs(y); S=S+(x+y)**2; pr=al_*r*t; i3,j3=np.minimum(r,3),np.minimum(t,3); R=R+al_*r*r-lc[r]+np.where(x*y>0,pr-D[i3,j3],0)-np.where(x*y<0,pr-E[i3,j3],0)
        s=R-ph[S]
        if c1==0: s[N,N,N]=9.
        flat=(S==0); check(s[flat].min()>=-1e-9 and all(Q(c['e'][z*2])>=Q(c['l'][int(z)-1]) for z in '123'),'(P) alternating plaquettes'); s=np.where(flat,9.,s); cnt+=s.size; j=np.unravel_index(s.argmin(),s.shape); worst=min(worst,s.min()); check(worst>1e-9,'(P) fails at the plaquette %s: %.2e'%([c1,int(c2[j]),int(c3[j]),int(c4[j])],worst))
    print('(P) %d plaquettes with entries up to %d, smallest slack %.3e'%(cnt,N,worst))
    C1=al-mpq(c['d']['11']); P0=B0-6*al+6*mpq(c['l'][0]); T,p=one_loop(float(B0-6*al),al_,l,D,E,float(P0),C1); G=Gas(T,p,True,scale); V,K=G.area_sum(); bb=float(mp.fsum(y/x for x,y in zip(u,w))); ub=float(mp.fsum(y*x for x,y in zip(u,w))); cr=4*np.pi**2*bb*K*(1+1e-12)
    print('p %.6f tau %.6f growth %.6f V %.6f  A_4 %.6f A_100 %.6e'%(p,T,G.q,V,G.A[4],G.A[100])); print('4 pi^2 K E(1/u) <= %.5f'%cr); check(cr<1,'criterion %.4f >= 1'%cr); print('kappa >= %.4f'%((1-cr**.5)**2/ub))
def constant(b):
    B=2*mp.pi**2*mpq(b); z=np.zeros((4,4)); return one_loop(float(B/12),float(B/96),np.zeros(4),z,z,float(B/12),B/96)
def villain(b):
    T,p=constant(b); G=Gas(T,p); V,K=G.area_sum(); cr=4*np.pi**2*float(Q(b))*K; print('b %s growth %.6f V %.6f 4 pi^2 K b <= %.5f'%(b,G.q,V,cr)); check(cr<1,'criterion %.4f >= 1'%cr); print('kappa >= %.4f'%(float(Q(b))*(1-cr)))
def perimeter(beta,b):
    kernel(beta,[1/mpq(b)],[mp.mpf(1)]); T,p=constant(b); G=Gas(T,p,False); out=None
    for a in np.arange(.003,.12,.0015):
        V=G.solve(np.exp(a))
        if V is None or V-1>a: 
            if out: break
            continue
        z=np.exp(a); r=max([t for t in np.arange(1.0005,1.3,.0005) if G.q*z*t<1 and G.solve(z*t)],default=None)
        if not r or r<=1: break
        rr=r*z; n=1024; y=z*np.exp(2j*np.pi*np.arange(n)/n); v=np.ones(n,complex)
        for _ in range(3000):                                # power series V(s) on the circle |s|=e^a ; its coefficients are positive
            x=G.q*y*v; nv=1+sum(G.w[i]*x**i for i in range(4,L+1,2))+G.T*x**(L+2)/(1-x*x); done=abs(nv-v).max()<1e-15; v=nv
            if done: break
        co=np.fft.fft(v).real/n; j=np.arange(4,201); head=((abs(co[4:201])+1e-15)*j**3).sum(); m=np.arange(201,20001.); tail=(m**3*np.exp(-m*np.log(r))).max()*(G.solve(rr*(1-1e-9))-1)
        c=.2527310101*(1/(2*float(Q(b)))+2*np.pi**2*3/2048*(head+tail))
        if out is None or c<out[0]: out=(c,a,V)
    check(out is not None,'no a with V(e^a) <= 1+a; growth %.4f'%G.q); print('beta %s, b %s: a = %.4f, V(e^a)-1 = %.5f, c <= %.4f'%(beta,b,out[1],out[2]-1,out[0]))
if __name__=='__main__':
    v=sys.argv[1:]; scale=1.
    if '--altered-count' in v: v.remove('--altered-count'); scale=1.02
    try:
        {'villain':lambda:villain(v[1]),'perimeter':lambda:perimeter(v[1],v[2])}.get(v[0],lambda:massless(v[0],scale))(); print('RESULT program 2: ACCEPTED',*[x.split('/')[-1] if 'json' in x else x for x in v])
    except Refused as r: print('RESULT program 2: REFUSED:',r); sys.exit(1)
