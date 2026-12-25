# Program 2 for the paced model, written separately: map from one insolation trough to the next, closed form of v in state g, cell recursion in state d; own table of the insolation (mpmath).
# The constants c0, c1 of the interpolation lemma are computed here from the zeros of the Peano kernel.
# usage: paced2.py TABLE.gz ti_lo ti_hi tg_lo tg_hi td_lo td_hi I0_lo I0_hi V0_lo V0_hi mindepth maxdepth [part nparts]     environment: ETA, LIP
import os, sys, gzip, numpy as np, time
from mpmath import mp, mpf
mp.dps=40; START=2000; M=24; ETA=float(os.environ.get('ETA','.0048')); LIP=float(os.environ.get('LIP','.0168')); TM=975.; h=1./M; PAD=1e-9
def lemma(S=2000): # sup over s of int |k(s,u)| du for p and for its derivative; k is a polynomial in u between -1,0,s,1,2: exact integrals between its zeros
    P=np.polynomial.polynomial; b=[0,0]
    for s in np.linspace(0,1,S+1):
        w=np.array([(-s+2*s**2-s**3)/2,1-2.5*s**2+1.5*s**3,.5*s+2*s**2-1.5*s**3,(s**3-s**2)/2]); v=np.array([(-1+4*s-3*s**2)/2,-5*s+4.5*s**2,.5+4*s-4.5*s**2,1.5*s**2-s])
        for n,(c,head) in enumerate(((w,[s*s/2,-s,.5]),(v,[s,-1.,0.]))):
            tot=0; pts=[-1.,0.,s,1.,2.]
            for lo,hi in zip(pts[:-1],pts[1:]):
                if hi-lo<1e-12: continue
                k=np.zeros(3); mid=(lo+hi)/2
                if mid<s: k+=head
                for i in range(-1,3):
                    if mid<i: k-=c[i+1]*np.array([i*i/2,-i,.5])
                z=[x.real for x in np.roots(k[::-1]) if abs(x.imag)<1e-9 and lo<x.real<hi] if np.abs(k[1:]).max()>1e-14 else []; q=sorted([lo,hi]+z); K=P.polyint(k); tot+=sum(abs(P.polyval(y,K)-P.polyval(x,K)) for x,y in zip(q[:-1],q[1:]))
            b[n]=max(b[n],tot)
    return b[0]+.5/S*.17+1e-9,b[1]+.5/S*2.5+1e-9     # change with s over half a cell: the first integral at most at the rate c1, the second at most at the rate 2.5
def nodes(path):
    ph=65*mp.pi/180; Wl=[]
    for k,l in enumerate(gzip.open(path,'rt')):
        if k>2600: break
        t,e,o,w=[mpf(x.replace('D','E')) for x in l.split()]; assert t==-k
        lam=mp.pi/2; dec=mp.asin(mp.sin(o)*mp.sin(lam)); H=mp.acos(-mp.tan(ph)*mp.tan(dec)); nu=lam+mp.pi-w       # daily mean insolation at true solar longitude lam
        Wl.append((1+e*mp.cos(nu))**2/(1-e**2)**2*(H*mp.sin(ph)*mp.sin(dec)+mp.cos(ph)*mp.cos(dec)*mp.sin(H)))
    m=mp.fsum(Wl)/2601; s=mp.sqrt(mp.fsum((x-m)**2 for x in Wl)/2601); return np.array([float((x-m)/s) for x in Wl])
Y=nodes(sys.argv[1]); K=START; N=K*M
# spline on [age k+1, age k], s in [0,1] forward in time
ks=np.arange(K-1,-1,-1); yy=np.append(Y,0); ym=lambda k:np.where(k>=0,Y[np.maximum(k,0)],3*Y[0]-3*Y[1]+Y[2])
p0,p1=ym(ks+1),ym(ks); m0,m1=(ym(ks)-ym(ks+2))/2,(ym(ks-1)-ym(ks+1))/2
def H3(s,d):
    if d==0: c=(2*s**3-3*s**2+1,s**3-2*s**2+s,-2*s**3+3*s**2,s**3-s**2)
    if d==1: c=(6*s*s-6*s,3*s*s-4*s+1,6*s-6*s*s,3*s*s-2*s)
    if d==2: c=(12*s-6,6*s-4,6-12*s,6*s-2)
    if d==-1: c=(s**4/2-s**3+s,s**4/4-2*s**3/3+s*s/2,s**3-s**4/2,s**4/4-s**3/3)
    return np.outer(p0,c[0])+np.outer(m0,c[1])+np.outer(p1,c[2])+np.outer(m1,c[3])
s=np.arange(M+1)/M; I0_,I1_,I2_,Jm=H3(s,0),H3(s,1),H3(s,2),H3(s,-1)
c2=np.maximum(abs(I2_[:,:-1]),abs(I2_[:,1:])).ravel(); c3=np.repeat(abs(12*p0+6*m0-12*p1+6*m1),M)
IL=np.minimum(I0_[:,:-1],I0_[:,1:]).ravel()-c2*h*h/8-PAD-ETA; IU=np.maximum(I0_[:,:-1],I0_[:,1:]).ravel()+c2*h*h/8+PAD+ETA
SL=np.minimum(I1_[:,:-1],I1_[:,1:]).ravel()-c3*h*h/8-PAD-LIP; dJ=(Jm[:,1:]-Jm[:,:-1]).ravel(); J=np.concatenate([[0],np.cumsum(dJ)]); smax=abs(I1_).max()+LIP
age=lambda i:K-i*h
class Amb(Exception): pass
def solve(P,v0=(-10.,18.)):
    (tl,th),(gl,gh),(dl,dh),(i0l,i0h),(vl,vh)=P; Al,Ah,Gl,Gh,Dl,Dh=1/th-1e-14,1/tl+1e-14,1/gh-1e-14,1/gl+1e-14,1/dh-1e-14,1/dl+1e-14
    neg=IU<i0l; can=~neg; sure=IL>=i0h; cR=IL<i0h
    R=[0]+[i for i in np.nonzero(neg[1:]&~neg[:-1])[0]+1]+[N]; ev=0.5*Ah*smax*h*h/4+PAD
    e0,e1=np.exp(-Dh*h)*(1-1e-14),np.exp(-Dl*h)*(1+1e-14)
    def gflow(i,a,b,iend,out,win):
        # state g at grid point i, v in [a,b]; returns nothing, appends to out the sets at iend
        while True:
            t=np.arange(0,iend-i+1)*h; q=J[i:iend+1]-J[i]
            lo=a+Gl*t-np.maximum(Al*q,Ah*q)-Ah*ETA*t-PAD; hi=b+Gh*t-np.minimum(Al*q,Ah*q)+Ah*ETA*t+PAD
            if iend==i: out.append((a,b)); return
            cl=np.minimum(lo[:-1],lo[1:])-ev; ch=np.maximum(hi[:-1],hi[1:])+ev; iu=IU[i:iend]; il=IL[i:iend]
            pos=can[i:iend]&(iu+ch>vl-PAD)
            if not pos.any(): out.append((lo[-1],hi[-1])); return
            f=int(np.argmax(pos)); x=f; na=0     # cells of the up-crossing where I may be on both sides of I0: the state may toggle there, which only lowers v
            while x<iend-i and not sure[i+x] and pos[x]: x+=1; na+=1
            if na: infl=na*h*(Gh+Dh*max(0,ch[f:f+na].max()))+PAD; cl=cl.copy(); cl[f:]-=infl; lo=lo.copy(); lo[f+1:]-=infl
            cer=sure[i:iend]&(il+cl>vh+PAD); c=int(np.argmax(cer)) if cer.any() else None
            e=f
            while e<iend-i and pos[e] and (c is None or e<c): e+=1
            closed=(c is not None and e==c); last=c if closed else e-1
            # entry sets per cell: v+I>=V0 at the moment of the switch; still in g after a sure cell means v+I<=V0 there
            aa=np.maximum(cl[f:last+1],vl-iu[f:last+1]-PAD); bb=ch[f:last+1].copy(); g_=h*np.maximum(0,Gh-np.minimum(Al*il,Ah*il))
            for k in range(f+1,last+1):
                if sure[i+k-1]: bb[k-f]=min(bb[k-f],vh-il[k-1]+g_[k-1]+g_[k]+2*ev)
            V1,V2=aa.min(),bb.max()
            ends=dflow(i+f,i+last,aa,bb,iend,out,win)
            win.append((i+f,i+last+1,closed,V1,V2)+ends)
            if closed: return
            # those that stay in g: v(t)+I(t)<=V0 at all sure times of the window
            ii=i+last+1; b2=hi[last+1]
            for k in range(f,last+1):
                if sure[i+k]: b2=min(b2,vh-il[k]+PAD+(ii-(i+k))*h*max(0,Gh-min(Al*il[k:last+1].min(),Ah*il[k:last+1].min()))+ev)
            a=lo[last+1]; i=ii
            if b2<a: return
            b=b2
    def dflow(k1,k2,aa,bb,iend,out,win):
        lo,hi=1e9,-1e9; G=None; r1=None; r2=None; k=k1; pre=True   # pre: I has not yet been surely above I0, state may toggle
        while k<iend:
            if k<=k2: a,b=aa[k-k1],bb[k-k1]; lo=min(lo,a); hi=max(hi,b)
            m=dJ[k]/h; x1,x2=min(Al*(m-ETA),Ah*(m-ETA)),max(Al*(m+ETA),Ah*(m+ETA)); w=Ah*h*h*Dh*max(abs(IL[k]),abs(IU[k]))
            n1=min(lo*e0,lo*e1)-h*x2-w-PAD; n2=max(hi*e0,hi*e1)-h*x1+w+PAD
            if k<=k2: rt=h*(Gh+Ah*3.4+Dh*max(abs(a),abs(b))); n1=min(n1,a-rt); n2=max(n2,b+rt)
            if pre and sure[k]:
                pre=False
            if pre and k>k2 and not can[k]: G=(lo,hi); r2=iend; gflow(k,lo,hi,iend,out,win); return (k,)
            if pre and cR[k]:
                rr=h*(Gh+Ah*max(abs(IL[k]),abs(IU[k]))+Dh*max(abs(lo),abs(hi))); n1,n2=min(n1,lo-rr),max(n2,hi+rr)
            elif cR[k]:
                if r1 is None: r1=k
                rr=h*(Gh+Ah*max(abs(IL[k]),abs(IU[k]))+Dh*max(abs(lo),abs(hi))); u1,u2=min(lo,n1)-rr,max(hi,n2)+rr
                if G is not None: g1=h*(Gl-max(Al*IU[k],Ah*IU[k])); g2=h*(Gh-min(Al*IL[k],Ah*IL[k])); u1,u2=min(u1,G[0]+g1-PAD),max(u2,G[1]+g2+PAD)
                if can[k] and u2+IU[k]>=vl:
                    if age(k)<TM: raise Amb('retrigger in return window')
                    n1,n2=min(n1,u1),max(n2,u2)
                G=(u1,u2); r2=k+1
            elif G is not None: gflow(k,G[0],G[1],iend,out,win); G=None
            lo,hi=n1,n2; k+=1
        if pre: out.append((lo,hi))
        elif G is not None and r2==iend: out.append(G)
        elif iend==N: out.append((lo,hi))
        else: raise Amb('not returned')
        return (r1 if r1 is not None else iend,)
    sets=[v0]; W=None; res=[]; vmax=-9; vmin=9; kapm=0
    # the start in state d at age 2000 is covered by a d-branch over the first cycle
    for j in range(len(R)-1):
        i,iend=R[j],R[j+1]; out=[]; wins=[]
        if j==0: dflow(i,i,[v0[0]],[v0[1]],iend,out,[])
        for a,b in sets: w=[]; gflow(i,a,b,iend,out,w); wins.append(w)
        out.sort(); mg=[]
        for a,b in out:
            if mg and a<=mg[-1][1]+.02: mg[-1][1]=max(mg[-1][1],b)
            else: mg.append([a,b])
        sets=[tuple(x) for x in mg]
        if W is None and age(i)<=TM+25: W=None
        ti=age(i)
        if age(iend)<TM and ti<TM+30:
            pass
        typ=[('none' if not w else ('one' if len(w)==1 and w[0][2] else 'amb')) for w in wins]
        if wins and any(w and age(min(x[0] for x in w))<TM for w in wins):
            if set(typ)!={'one'}: raise Amb('branch at %.1f'%age(i))
            f=min(w[0][0] for w in wins); l=max(w[0][1] for w in wins); r=min(w[0][5] for w in wins); V2=max(w[0][4] for w in wins)
            if l>=r: raise Amb('window')
            m=(SL[f:l]+Gl-np.maximum(Al*IU[f:l],Ah*IU[f:l])).min()
            if m<=.02: raise Amb('slope')
            if ((IL[f:l]<P[3][1])&(SL[f:l]<=0)).any(): raise Amb('flicker')       # I must rise where it can still be below I0
            kp=max(1,(Dh*max(V2,0)+Gh)/m-1); kapm=max(kapm,kp)
            if W is None: W=max(w[0][4] for w in wins)-min(w[0][3] for w in wins)+(l-f)*h*1.; kp=1   # width of the set when all are in d
            W*=kp*np.exp(-Dl*(r-l)*h)*(1+1e-12); res.append((age(f),age(l),age(r),W))
        elif W is not None and set(typ)!={'none'}: raise Amb('late branch')
    return res,kapm,sets
if __name__=='__main__':
    q=[float(x) for x in sys.argv[2:12]]; full=[(q[2*i],q[2*i+1]) for i in range(5)]; mind,maxd=int(sys.argv[12]),int(sys.argv[13]); part,npart=(int(sys.argv[14]),int(sys.argv[15])) if len(sys.argv)>14 else (0,1)
    c0,c1=lemma(); print('interpolation lemma: c0 <= %.5f, c1 <= %.5f'%(c0,c1)); assert c0<=.048 and c1<=.168
    print('nodes Y0 %.15f Y1000 %.15f, |p| <= %g, Lip(p) <= %g'%(Y[0],Y[1000],ETA,LIP)); t0=time.time()
    scale=[.5,.15,.13,1.,1.]; st=[(tuple(full),0,0)]; ok=bad=runs=0; T=None; why={}; wm=[0,0,0]; km=0; nid=0
    while st:
        P,dep,_=st.pop(); r=None
        if dep>=mind:
            if dep==mind:
                nid+=1
                if nid%npart!=part: continue
            runs+=1
            try:
                r,kp,_s=solve(P)
                if len(r)!=13: r=None; why['count']=why.get('count',0)+1
            except Amb as e:
                key=str(e)[:8]
                if dep>=maxd: why[str(e)]=why.get(str(e),0)+1
        if r is None:
            if dep>=maxd: bad+=1; print('BAD',P); continue
            i=max(range(5),key=lambda i:(P[i][1]-P[i][0])*scale[i]); m=(P[i][0]+P[i][1])/2
            for s2 in ((P[i][0],m),(m,P[i][1])): st.append((P[:i]+(s2,)+P[i+1:],dep+1,0))
            continue
        ok+=1; km=max(km,kp); a=np.array(r)
        if T is None: T=a.copy()
        else: T[:,0]=np.maximum(T[:,0],a[:,0]); T[:,1]=np.minimum(T[:,1],a[:,1]); T[:,2]=np.maximum(T[:,2],a[:,2]); T[:,3]=np.maximum(T[:,3],a[:,3])
    if T is not None:
        for x in T: print('  onset [%.3f,%.3f] first possible end %.3f  W<=%.3g'%tuple(x))
    print('RESULT %s cells ok %d bad %d runs %d largest factor %.3g time %.0f s'%('PASS' if bad==0 and ok else 'FAIL',ok,bad,runs,km,time.time()-t0),why)
