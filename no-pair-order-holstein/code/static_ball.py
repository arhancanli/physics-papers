# Inequality (S) of Section 11 (condition (G) for U >= 1.75 kappa, d = 2, and U >= 1.5 kappa, d >= 3): RIGOROUS, ball arithmetic (Arb).
# Units kappa = 1, T = 4 tau^2 = 2/d. Variables alpha, q = G - alpha, mu; G + alpha = q + 2 alpha =: y; the lemma on one level gives q y <= T.
# numpy only proposes the level; every accepted box is proved with balls. Levels r_i = g + (1.7U-g) i/36, i = 0..36, with both signs, and U.
# With the argument --control: U = 1.60 kappa, d = 2 must NOT be provable (exit code 1).
import sys, math, numpy as np
from flint import arb, fmpq, ctx
ctx.prec=80
def bal(s): return arb(fmpq(*s))
def run(d,U,g,marg):
    Ua,ga,ma=bal(U),bal(g),bal(marg); T=arb(fmpq(2,d)); Uf,gf,mf,Tf=float(Ua),float(ga),float(ma),2/d; zero=arb(0)
    rf=np.array([gf+(1.7*Uf-gf)*i/36 for i in range(37)]); ra=[ga+(bal((17*U[0],10*U[1]))-ga)*i/36 for i in range(37)]
    top=gf*(1+1e-12); assert bool(arb(top)>=ga) and bool(T.sqrt()<=arb(1.01))   # alpha in [0,top]; q <= sqrt(T) <= 1.01
    st=[(0.,top,0.,1.01,-1.,1.)]; n=0; worst=-9.
    while st:
        a1,a2,q1,q2,m1,m2=st.pop(); n+=1
        if q1*(q1+2*a1)>Tf+1e-9 and bool(arb(q1)*(arb(q1)+2*arb(a1))>T): continue      # impossible box
        y1=q1+2*a1; yy=max(y1,1e-300)
        ep=min(max(.5*(Tf/yy-q1),0),1e7); em=min(max(.5*(Tf/max(q1,1e-300)-y1),0),1e7)
        Lp=np.maximum(rf,np.sqrt((rf-ep)**2+Tf)-ep); Lm=np.maximum(rf,np.sqrt((rf-em)**2+Tf)-em)
        c=[a2-(a2+m)**2/(2*Uf) if Uf-m>=a2 else Uf/2-m for m in (m1,m2)]
        vp=q2+np.maximum(c[0]+(rf+m1)**2/(2*Uf),c[1]+(rf+m2)**2/(2*Uf))-Lp
        vm=q2+np.maximum(c[0]+(rf-m1)**2/(2*Uf),c[1]+(rf-m2)**2/(2*Uf))-Lm
        i=int(vp.argmin()); j=int(vm.argmin()); sg=1 if vp[i]<=vm[j] else -1; k=i if sg==1 else j; v=min(vp[i],vm[j])
        if v<=-mf-1e-7:
            r=ra[k]; A1,A2,Q1,Q2=arb(a1),arb(a2),arb(q1),arb(q2); Y1=Q1+2*A1
            den,oth=(Y1,Q1) if sg==1 else (Q1,Y1); lows=[r]                      # G(level) >= r
            if bool(den>0):
                e=(T/den-oth)/2                                                   # upper bound of e_+ or e_- on the box; the true value is >= 0
                if not bool(e>=0): e=zero if bool(e<0) else e.union(zero)
                lows.append(((r-e)**2+T).sqrt()-e)                                # G(level) >= H(r,e)
            for lo in lows:
                good=True
                for m in (arb(m1),arb(m2)):      # linear in mu for fixed alpha; concave in alpha for fixed mu, largest at U-mu
                    f=A2-(A2+m)**2/(2*Ua) if bool(Ua-m>=A2) else Ua/2-m
                    good=good and bool(Q2+f+(sg*r+m)**2/(2*Ua)-lo<=-ma)
                if good: break
            if good: worst=max(worst,v); continue
        w=(a2-a1,q2-q1,m2-m1); ax=w.index(max(w))
        if max(w)<1e-7: return False,"OPEN BOX near alpha=%.4f q=%.4f mu=%.4f"%(a1,q1,m1)
        b=[a1,a2,q1,q2,m1,m2]; h=.5*(b[2*ax]+b[2*ax+1]); L=b[:]; H=b[:]; L[2*ax+1]=h; H[2*ax]=h; st+= [tuple(L),tuple(H)]
        if n>3_000_000: return False,"TOO MANY BOXES"
    # mu >= 1, level -U, |alpha| <= g: X = (U^2-a^2-2mu(U+a))/2U + sqrt(a^2+T) - U decreases in mu; intervals in alpha at mu = 1
    N=4000; mx=arb(-9)
    for i in range(N):
        a=(-ga+2*ga*i/N).union(-ga+2*ga*(i+1)/N); x=(Ua*Ua-a*a-2*(Ua+a))/(2*Ua)+(a*a+T).sqrt()-Ua
        if not bool(x<arb(-12)/100): return False,"mu >= 1 fails"
        if bool(x.upper()>mx): mx=arb(x.upper())
    slope=1-ga/Ua
    return bool(slope>arb(33)/100),"boxes %d, largest accepted value %.7f | mu >= 1: at most %s, falling by at least %s per unit of mu"%(n,worst,mx.str(5),slope.str(4))
if '--control' in sys.argv:
    ok,txt=run(2,(8,5),(1002,1000),(2,1000)); print("control U=1.60 kappa, d=2:",txt)
    print("CONTROL","not provable, as it must be" if not ok else "PROVED: SOMETHING IS WRONG"); sys.exit(0 if ok else 1)
allok=True
for d,U,g,m in ((2,(7,4),(1002,1000),(2,1000)),(3,(3,2),(1001,1000),(4,10000))):
    ok,txt=run(d,U,g,m); allok&=ok; print("d=%d U=%g kappa g=%g delta=%g:"%(d,U[0]/U[1],g[0]/g[1],m[0]/m[1]),"proved |" if ok else "NOT PROVED |",txt,flush=True)
print("RESULT static_ball:","PROVED (ball arithmetic)" if allok else "FAILED")
