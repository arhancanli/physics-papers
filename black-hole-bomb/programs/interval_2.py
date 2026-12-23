#!/usr/bin/env python3
"""usage: interval_2.py a WORKDIR SECONDS : largest growth rate for 0.8 Om <= mu <= 1.05 Om at one spin, l=m=1.  Shares nothing with interval_1.py.
Analyticity and bound of g(s)=(w*(s)-conj w*(conj s))/2i on |s-s0|<=H2: region_o (differential equation, numpy models), the mode is the one with
|nu-nu_ref|<0.05.  Node values: program W (Rouche radius 1e-18).  Interpolation: exact rational arithmetic; Hermite remainder.
First 8 nodes per piece, then 13 nodes for the pieces that can contain the maximum."""
import region_o as D, wronskian as A, numpy as np, sys, json, math, time, os
from fractions import Fraction as Q
from flint import arb, acb, ctx
sp,wd,secs=sys.argv[1],sys.argv[2],float(sys.argv[3]); slo,shi=.8,1.05; out=os.path.join(wd,'interval_2_%s.jsonl'%sp); T0=time.time(); cf=json.load(open(os.path.join(D.DATA,'nu_ref.json')))['cf']
a=float(sp); bf=math.sqrt(1-a*a); t0=a/(1+bf); O=t0/2; rows=[json.loads(l) for l in open(out)] if os.path.exists(out) else []; s=rows[-1]['s1'] if rows else slo
ctx.dps=50; ba=(1-arb(sp)**2).sqrt(); Oa=arb(sp)/(2*(1+ba)); H2=rows[-1]['H2'] if rows else .006
def frac(x):
    m,e=x.mid().man_exp(); m,e=int(m),int(e); return Q(m)*(Q(2)**e)
def bounds(c,K):
    r=Q(1,K); res=[]
    for i in range(K):
        x=Q(2*i+1,K)-1; q=list(c); n=len(q)
        for u in range(n-1):
            for v in range(n-2,u-1,-1): q[v]+=x*q[v+1]
        rest=sum((abs(q[j])*r**j for j in range(3,n)),Q(0)); ends=[q[0]+q[1]*r+q[2]*r*r,q[0]-q[1]*r+q[2]*r*r,q[0]]
        if q[2]!=0 and abs(q[1]/(2*q[2]))<r: ends.append(q[0]-q[1]*q[1]/(4*q[2]))
        res.append((float(min(ends)-rest)-1e-24,float(max(ends)+rest)+1e-24,float(q[0])))
    return res
def piece(s,H2,nn):
    while True:
        h=H2/4*(1-1e-9); s0=s+h; o=D.model(np.array([t0]),np.array([s0]),1e-14,H2,.05,cf,1,NF=D.nf(np.array([t0]),np.array([s0*.98]))); q=float(o['q'][0])
        if q<.98: break
        H2*=.85; assert H2>1e-4
    k,w,n_=o['k'],o['w'],o['nu']; G=float((k*k*(w.inv()*((4*k+n_).inv()))).up()[0])*q*.05*1.0001
    R=4+math.sqrt(15)-1e-9; err=1.01*G*(4/3.)*2/(R**nn-1)*1.001+1e-17; xs=[math.cos(math.pi*(j+.5)/nn) for j in range(nn)]; X=[];Y=[]
    for x in xs:
        sj=s0+h*x; mu=arb(sj)*Oa; muf=float(mu.mid()); nu=float(sum(q_*muf**(2*i)*t0**j for i,r in enumerate(cf) for j,q_ in enumerate(r))); kk=2*muf*muf/(nu+math.sqrt(nu*nu+8*muf*muf)); w0=math.sqrt(kk*(nu+kk))
        g=A.grid(kk,bf,24); z=A.secant(ba,mu,acb(w0),1,g,tol='1e-21',dw='1e-8'); ok=A.certify(ba,mu,z,1,g,'1e-8','1e-13','1e-18'); assert ok[0],ok
        k1=(mu*mu-z*z).sqrt(); nz=(2*z*z-mu*mu)/k1; assert abs(complex(float(nz.real.mid()),float(nz.imag.mid()))-nu)<.04       # the mode of the disc |nu-nu_G|<0.05
        X.append((Q(sj)-Q(s0))/Q(h)); Y.append(frac(z.imag))
    dd=list(Y)                                                    # Newton form -> monomials, exact
    for i in range(1,nn):
        for j in range(nn-1,i-1,-1): dd[j]=(dd[j]-dd[j-1])/(X[j]-X[j-i])
    c=[dd[-1]]
    for i in range(nn-2,-1,-1):
        c=[Q(0)]+c
        for j in range(len(c)-1): c[j]-=X[i]*c[j+1]
        c[0]+=dd[i]
    c=[Q(int(v*2**140),2**140) for v in c]; sub=bounds(c,160 if nn==13 else 20)
    return dict(s0=s0,h=h,s1=s0+h*(1-1e-12),H2=H2,n=nn,q=q,G=G,err=err,sub=[(v[0]-err,v[1]+err,v[2]-err) for v in sub])
while s<shi and time.time()-T0<secs:
    d=piece(s,H2,8); rows.append(d); open(out,'a').write(json.dumps(d)+'\n'); s=d['s1']; H2=min(.012,d['H2']*1.1)
if s<shi: print('PARTIAL s=%.4f'%s); sys.exit(0)
while True:                                                       # refine
    L=max(v[2] for d in rows for v in d['sub']); I=[i for i,d in enumerate(rows) if d['n']==8 and max(v[1] for v in d['sub'])>=L]
    if not I: break
    if time.time()-T0>=secs: print('PARTIAL %d pieces to refine'%len(I)); sys.exit(0)
    i=I[0]; d=rows[i]; e=piece(d['s0']-d['h'],d['H2'],13); assert e['h']==d['h']; rows[i]=e; open(out,'w').write(''.join(json.dumps(x)+'\n' for x in rows))
U=max(v[1] for d in rows for v in d['sub']); loc=[d['s0']+d['h']*((2*i+e)/len(d['sub'])-1) for d in rows for i,v in enumerate(d['sub']) if v[1]>=L for e in (0,2)]
print('RESULT interval-2 a=%s: mu in [%.6f,%.6f], %d pieces, largest rate in [%.11e,%.11e], attained only for mu in [%.5f,%.5f] OK'%(sp,slo*O,shi*O,len(rows),L*(1-1e-13),U*(1+1e-13),min(loc)*O-5e-6,max(loc)*O+5e-6))
