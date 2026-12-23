#!/usr/bin/env python3
"""usage: interval_1.py a WORKDIR SECONDS : growth rate for all masses 0.8 Om <= mu <= 1.05 Om at one spin, l=m=1 (region models F1, program F).
Piece |s-s0|<=H2 complex: nu* within r of an affine function.  g(s)=(w*(s)-conj w*(conj s))/2i is analytic there and |g|<=G=r sup|dw/dnu|.
12 Chebyshev nodes on |s-s0|<=H2/4: interpolation error <=4G R^-11/(R-1), R=4+sqrt 15.  Pieces are linked: the same zero at common ends."""
import region_f1 as C, fraction as B, sys, json, math, time, os
from flint import arb, acb, ctx
a,wd,secs=sys.argv[1],sys.argv[2],float(sys.argv[3]); slo,shi=.8,1.05; out=os.path.join(wd,'interval_1_%s.jsonl'%a); T0=time.time()
P=170; B.setP(P); bB=B.bof(a); OB=B.half(B.csqrt(B.div(B.sub(B.it(1),bB),B.add(B.it(1),bB)))); b=bB[0]/B.ONE; n=12
rows=[json.loads(l) for l in open(out)] if os.path.exists(out) else []
s=rows[-1]['s1'] if rows else slo; guess=rows[-1]['nu'] if rows else 2-2.05*(slo*OB[0]/B.ONE)**2; H2=rows[-1]['H2'] if rows else .012
def toarb(z): return arb(z)/arb(B.ONE)
while s<shi and time.time()-T0<secs:
    while True:
        h=H2/4*(1-1e-9); s0=s+h
        c=None
        for q in (.06,.035,.02,.012):
            try: c=C.Cell(b,s0,1e-12,H2,1,guess,rho=q,newton=9 if not rows else 3); break
            except (ArithmeticError,ZeroDivisionError): pass
        if c: break
        H2/=1.4
        assert H2>1e-4
    r=c.r; g=c.G[1]
    for q in (.4,.15):
        try: e=C.Cell(b,s0,1e-12,H2,1,c.n0,c.G,rho=q*c.rho,N=c.N,newton=0); r=min(r,e.r)
        except (ArithmeticError,ZeroDivisionError): break
    if rows: p=rows[-1]; v=abs(p['nu']-(c.n0+g*(s-s0))); assert v+r+1e-9<p['rho'] or v+p['r']+1e-9<c.rho,'link'
    ctx.prec=90; x=acb(arb(0,1),arb(0,1)); sv=acb(s0)+H2*x; bb=acb(arb(b,1e-12)); O=((1-bb)/(1+bb)).sqrt()/2; mu=sv*O
    nu=acb(c.n0)+acb(c.G[1]*H2)*x+acb(arb(0,r),arb(0,r)); kap=2*mu/(nu+(nu*nu+8*mu*mu).sqrt()); k=kap*mu; w=mu*(1-kap*kap).sqrt()
    G=C.U(k*k/(w*(4*k+nu)))*r*1.0001; Rb=4+math.sqrt(15)-1e-9; err=4*G*Rb**-(n-1)/(Rb-1)*1.0001
    val=[]; N=int((53/(4*math.sqrt(4*float((k.real*b).mid()))))**2)
    for j in range(n):
        sj=s0+h*math.cos(math.pi*(j+.5)/n); mu=B.mul(OB,(int(sj*B.ONE),0,0)); m=mu[0]/B.ONE; nn=c.n0+c.G[1]*(sj-s0)
        kk=2*m*m/(nn+math.sqrt(nn*nn+8*m*m)); w0=math.sqrt(kk*(nn+kk)); z=B.root(bB,mu,(int(w0*B.ONE),0,0),1,N//4+150,w1=(int((w0+1e-7)*B.ONE),0,0),tol=B.ONE//10**12); z=B.root(bB,mu,z,1,N,w1=(z[0]+B.ONE//10**11,z[1],0),it_=2,tol=B.ONE//10**19)
        ok,rt=B.certify(bB,mu,z,1,N,8,14,19); assert ok
        # same zero as in the cell: nu of the disc |w-z|<1e-19 lies within rho of the reference
        zz=acb(toarb(z[0]),toarb(z[1])); ma=toarb(mu[0]); k1=(ma*ma-zz*zz).sqrt(); nz=(zz*zz-k1*k1)/k1; assert abs(complex(float(nz.real.mid()),float(nz.imag.mid()))-nn)+1e-10<c.rho
        val.append(toarb(z[1])+arb(0,'1.1e-19'))
    cf=[sum((val[j]*arb.cos_pi(arb(i)*(2*j+1)/(2*n)) for j in range(n)),arb(0))*2/n for i in range(n)]; cf[0]=cf[0]/2
    def ev(t):
        b1=b2=arb(0)
        for q in reversed(cf[1:]): b1,b2=2*t*b1-b2+q,b1
        return t*b1-b2+cf[0]
    def dv(t):   # sum j c_j U_{j-1}
        u0,u1=arb(0),arb(1); q=arb(0)
        for i in range(1,n): q=q+i*cf[i]*u1; u0,u1=u1,2*t*u1-u0
        return q
    K=80; sub=[]
    for i in range(K):
        t=arb((2*i+1)/K-1); d=dv(t+arb(0,1.0001/K)); v=ev(t)+d*arb(0,1.0001/K)+arb(0,err); sub.append((float(v.lower()),float(v.upper())))
    d=dict(s0=s0,s1=s0+h,H2=H2,nu=c.n0+c.G[1]*h,r=r,rho=c.rho,G=G,err=err,cheb=[float(q.mid()) for q in cf],lo=min(v[0] for v in sub),hi=max(v[1] for v in sub),sub=sub,h=h); rows.append(d)
    open(out,'a').write(json.dumps(d)+'\n'); s=d['s1']; guess=d['nu']; H2=min(.02,H2*1.25)
if s<shi: print('PARTIAL s=%.4f'%s); sys.exit(0)
O=OB[0]/B.ONE; L=max(v[0] for d in rows for v in d['sub']); U=max(v[1] for d in rows for v in d['sub'])
loc=[d['s0']+d['h']*((2*i+o)/80-1) for d in rows for i in range(80) if d['sub'][i][1]>=L for o in (0,2)]
print('RESULT interval-1 a=%s: mu in [%.6f,%.6f], %d pieces, error %.1e, largest rate in [%.11e,%.11e], attained only for mu in [%.5f,%.5f] OK'%(a,slo*O,shi*O,len(rows),max(d['err'] for d in rows)+2e-19,L*(1-1e-13),U*(1+1e-13),min(loc)*O-5e-6,max(loc)*O+5e-6))
