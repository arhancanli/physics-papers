#!/usr/bin/env python3
# PROGRAM B, part 1 (rigorous, written separately from program A): every Fourier mode has its own interval; Krawczyk test for (beta, c_m).
# usage: b_floquet.py OUT az w_az a1 w_a1 a2 w_a2 q w_q qzmax
import sys, os
from flint import arb, arb_mat, ctx
if os.path.exists(os.environ.get("STOPFILE") or "/nonexistent/stop"): sys.exit("REFUSED: stop file")
ctx.prec=128; M=int(os.environ.get("MODES","6"))
KT=int(os.environ.get("ARCS","1024")); ARC=[[((arb.pi()*m*(arb(2*j+1)+arb(0,1))/(2*KT)).cos(),(arb.pi()*m*(arb(2*j+1)+arb(0,1))/(2*KT)).sin()) for m in range(0,M+1)] for j in range(KT)]   # t-interval j: [j,j+1] (pi/2)/KT
def box(m,r): return m+arb(0,arb(r).upper())
def mag(x): return arb(abs(x).upper())
def run(out,*args,verbose=False,raw=False):   # raw: c_0=1 (not normalised), the factors 1/(2S) at the end of the file
    az,waz,a1,w1,a2,w2,q,wq,qz=[arb(x) for x in args]
    a=box(az,az*waz); Q=box(q,q*wq); Z=box(arb(0),qz)
    # z0=1+2 y cos2t+rest, y=qz/(4-3a); rest: |rest_mean|<=m0, |rest_osc|_1<=m1
    y=Z/(4-3*a); ym=mag(y)
    m0,m1=arb(0),arb(0)
    if qz>0:
        m0=arb(qz*ym); m1=arb(qz*ym)
        for _ in range(200):
            d=2*ym+m0+m1; nl=mag(a)*((1-d)**-2-1-2*d)   # |a[(1+D)^-2-1+2D]|<=a[(1-d)^-2-1-2d]
            n0=arb(((nl+mag(Z)*(2*ym+m1))/(3*arb(a.lower()))).upper()); n1=arb(((nl+2*mag(Z)*d)/(4-3*mag(a))).upper())
            if n0<=m0 and n1<=m1: break
            m0=m0 if n0<=m0 else arb((n0*arb("1.02")).upper()); m1=m1 if n1<=m1 else arb((n1*arb("1.02")).upper())
        else: raise RuntimeError("orbit")
        lip=(2*mag(a)*((1-d)**-3-1)+2*mag(Z))/(3*arb(a.lower())); assert lip<1
    d=2*ym+m0+m1
    def zpow(p):  # a*z0^-p = a(1 + e0 + 2 e1 cos2t + rest) : returns mode0, mode1 intervals and l1 rest
        # (1+D)^-p=1-pD+r, |r|<=(1-d)^-p-1-pd
        r=mag((1-d)**-p-1-p*d); return a*(1+arb(0,(p*m0+r).upper())), -p*a*y, arb((mag(a)*(p*m1+r)).upper())
    sigma=[]; CU=[]; CV=[]
    def hill(A0,A1,rest,b0):
        # X''+(A0+2 A1 cos2t+R)X=0, |R|_1<=rest ; unknowns v=[beta,c_m (m!=0,|m|<=M)], tail tau=sum_{|m|>M}|c_m|
        ms=[m for m in range(-M,M+1) if m]; n=len(ms)+1
        def F(v,tau,nc,am0=None,am1=None):
            B0=A0 if am0 is None else am0; B1=A1 if am1 is None else am1
            c={0:arb(1)}; c.update({m:v[i+1] for i,m in enumerate(ms)}); f=[]
            for m in [0]+ms:
                nb=(c[m-1] if abs(m-1)<=M else arb(0,tau.upper()))+(c[m+1] if abs(m+1)<=M else arb(0,tau.upper()))
                f.append(((v[0]+2*m)**2-B0)*c[m]-B1*nb-(arb(0,(rest*nc).upper()) if am0 is None else 0))
            return f
        def DF(v):
            J=arb_mat(n,n); c={0:arb(1)}; c.update({m:v[i+1] for i,m in enumerate(ms)}); col={m:i+1 for i,m in enumerate(ms)}
            for r,m in enumerate([0]+ms):
                J[r,0]=2*(v[0]+2*m)*c[m]
                if m: J[r,col[m]]=(v[0]+2*m)**2-A0
                for k in (m-1,m+1):
                    if k in col: J[r,col[k]]=J[r,col[k]]-A1
            return J
        mid=lambda x: arb(x.mid()); Am0,Am1=mid(A0),mid(A1); v=[arb((float(Am0.mid())+2*float(Am1.mid())**2)**.5 if b0 is None else b0)]+[arb(0)]*(n-1); 
        for _ in range(60):   # approximate solution
            f=arb_mat(n,1,F(v,arb(0),arb(0),Am0,Am1)); J=DF(v); Jm=arb_mat(n,n,[mid(J[i,j]) for i in range(n) for j in range(n)]); s=Jm.solve(f); v=[mid(v[i]-s[i,0]) for i in range(n)]
            if max(float(abs(s[i,0]).upper()) for i in range(n))<1e-30: break
        J=DF(v); C=arb_mat(n,n,[mid(J[i,j]) for i in range(n) for j in range(n)]).inv(); C=arb_mat(n,n,[mid(C[i,j]) for i in range(n) for j in range(n)])
        rad=[arb("1e-12")]*n
        for it in range(400):
            Y=[v[i]+arb(0,rad[i].upper()) for i in range(n)]; nc0=1+sum((mag(x) for x in Y[1:]),arb(0))
            gM=(2*(M+1)-1)**2-mag(A0); tau=arb(((mag(A1)*(mag(Y[1])+mag(Y[-1]))+rest*nc0)/(gM-2*mag(A1)-rest)).upper()); nc=nc0+tau
            f0=C*arb_mat(n,1,F(v,tau,nc)); E=C*DF(Y); new=[]
            for i in range(n):
                t=mag(f0[i,0])+sum((mag((1 if i==j else 0)-E[i,j])*rad[j] for j in range(n)),arb(0)); new.append(arb(t.upper()))
            if all(new[i]<rad[i] for i in range(n)): break
            rad=[rad[i] if new[i]<rad[i] else arb((new[i]*arb("1.1")+arb("1e-14")).upper()) for i in range(n)]
        else: raise RuntimeError("krawczyk")
        K=[v[i]+arb(0,new[i].upper()) for i in range(n)]; b=K[0]; assert b>0 and b<1; c={0:arb(1)}; c.update({m:K[i+1] for i,m in enumerate(ms)})
        # sum over |m|>M of |b+2m||c_m|: c_m=(...)/( (b+2m)^2-A0 ), factor |b+2m|/((b+2m)^2-A0)<=1/(2M+1-1)
        tw=(mag(A1)*(mag(c[M])+mag(c[-M])+2*tau)+rest*nc)/(2*M)
        SS=sum(((b+2*m)*c[m]*c[m] for m in c),arb(0))+arb(0,(tw*tau).upper()); assert SS>0
        # secular energy of a displacement at rest beta|Q|^2 and of a velocity beta|P|^2, supremum over the rf phase by intervals of t (c_m real: t in [0,pi/2] is enough)
        def supsq(co,rest):
            best=arb(0); K=len(ARC)
            for row in ARC:
                x=sum((co[m]*row[abs(m)][0] for m in co),arb(0)); yy=sum((co[m]*row[abs(m)][1]*(1 if m>0 else -1) for m in co if m),arb(0)); r=(x*x+yy*yy).upper()
                if r>best: best=arb(r)
            return (best.sqrt()+rest)**2
        CU.append(arb((b/(2*SS)*supsq({m:c[m]*(b+2*m) for m in c},tw)).upper())); CV.append(arb((b/(2*SS)*supsq(c,tau)).upper()))
        sq=1/(2*SS); s=arb(1) if raw else sq.sqrt(); sigma.append(sq); return b,{m:s*c[m] for m in c},arb((s*tau).upper())
    i0,i1,ir=zpow(3)
    R=[hill(box(a1,w1)-i0,Q-i1,ir,None),hill(box(a2,w2)-i0,-Q-i1,ir,None),hill(a+2*i0,Z+2*i1,2*ir,(3*float(a.mid()))**.5)]
    def pr(x,f): m=float(x.mid()); r=float((abs(x-arb(m))).upper())*(1+1e-13)+1e-300; print(repr(m),repr(r),end=" ",file=f)
    with open(out,"w") as f:
        pr(d,f); pr(a,f); print(M,file=f)
        for b,c,t in R:
            pr(b,f); print(repr(float(t.upper())*(1+1e-13)+1e-300),end=" ",file=f)
            for m in range(-M,M+1): pr(c[m],f)
            print(file=f)
        for l in range(3,41):
            x,y1,r=zpow(l+1); pr(x,f); pr(y1,f); print(repr(float(r.upper())*(1+1e-13)+1e-300),file=f)
        if raw:
            for x in sigma: pr(x,f); print(file=f)
    if verbose:
        for b,c,t in R: print("beta",b.str(6),"c0",c[0].str(5),"c1",c[1].str(4),"c-1",c[-1].str(4),"tail %.1e"%float(t.upper()))
        print("RESULT b_floquet OK, |z0-1|<= %.4g"%float(d.upper()))
    return max((float(x) for x in CU))*(1+1e-12),max((float(x) for x in CV))*(1+1e-12)
if __name__=="__main__": run(*sys.argv[1:11],verbose=True,raw=len(sys.argv)>11)
