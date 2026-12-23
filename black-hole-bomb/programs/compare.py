#!/usr/bin/env python3
"""Comparison with other work and with plain numbers.  Floating point unless the line says 'certified'."""
import json, math, os, sys
from mpmath import mp, mpf, mpc, sqrt, findroot, nstr
import plain, wronskian as W
from flint import arb, acb, ctx
HERE=os.path.dirname(os.path.abspath(__file__)); P=json.load(open(HERE+'/data/points.json')); bad=0
mp.dps=60
for a,mu in (('0.99','0.42'),('0.7','0.187'),('0.99','0.84')):                      # 1 separately written plain program
    p=[q for q in P if q['a']==a and q['mu']==mu][0]; z=plain.mode(a,mu,p['m']); d=abs(z-mpc(p['re'],p['im'])); bad+=d>mpf(10)**-33
    print('plain numbers a=%s mu=%s l=m=%d: Re %s Im %s, difference %s'%(a,mu,p['m'],nstr(z.real,25),nstr(z.imag,20),nstr(d,2)),flush=True)
ctx.dps=40; b=(1-arb('0.99')**2).sqrt(); p=[q for q in P if q['mu']=='0.42'][0]; w=acb(p['re'],p['im']); Q=W.Prob(b,arb('0.42'),w,1)      # 2 flux identity
y0,y1,n=420.,.02,1200; h=math.log(y0/y1)/n; R,Rp=Q.infinity(y0,70); sc=1/W.mid(R); R,Rp=R*sc,Rp*sc; S=arb(0); y=y0
for i in range(n+1):
    Y=acb(y); D=Y*(Y+Q.d); U=acb(0)
    for q in reversed(Q.Uy): U=U*Y+q
    fl=(D*Rp*acb(R.real,-R.imag)).imag; g=(U/D).imag*(R.real**2+R.imag**2)*y; S=S+(1 if i in(0,n) else 4 if i%2 else 2)*g*h/3
    if i<n: yn=y0*math.exp(-h*(i+1)); R,Rp=Q.step(y,R,Rp,acb(yn)-acb(y),18); R,Rp=W.mid(R),W.mid(Rp); y=yn
e=float((fl/S-1).mid()); bad+=abs(e)>1e-9; print("flux identity a=0.99 mu=0.42: Im(D R' conj R)(r+ + 0.02) against the integral of Im(U/D)|R|^2, relative difference %.1e"%e)
def fit(a): r=1+sqrt(1-a*a); O=a/(2*r); x=O*O; return O*(1-mpf('4.22296')*x+mpf('3.47889')*x*x)/(1-mpf('4.34825')*x+mpf('3.85449')*x*x)     # 3 published fit of mu_c
for a,m in (('0.5','0.1342830665536035057184808036'),('0.7','0.2053141931092117496273198497'),('0.9','0.3178551540315803807505096154'),('0.99','0.4478125490122981122558942846')):
    r=fit(mpf(a))/mpf(m)-1; bad+=abs(r)>1e-5; print('critical mass a=%s: published fit / certified value - 1 = %s'%(a,nstr(r,3)))
def cond(a,mu,w): b=sqrt(1-a*a); return (2*w*w-mu*mu)/sqrt(mu*mu-w*w)+1j*(2*w-a)/b                                                # 4 polynomial condition, l=m=1
for a,mu in (('0.99','0.42'),('0.9','0.293'),('0.7','0.187')):
    p=[q for q in P if q['a']==a and q['mu']==mu][0]; w=mpc(p['re'],p['im']); a_,m_=mpf(a),mpf(mu); D=sqrt(1-a_*a_); N=2
    c=[4-4*D*D,-4*a_+4j*N*D,a_*a_-N*N*D*D-2j*a_*N*D-(4-4*D*D)*m_*m_]; c=c+[-c[1]*m_*m_]; c=c+[-m_**4*D*D-c[3]*m_-c[2]*m_**2-c[1]*m_**3-c[0]*m_**4]
    Z=[z for z in mp.polyroots(c,maxsteps=500,extraprec=300) if abs(cond(a_,m_,z)-2)<mpf(10)**-20]
    print('polynomial condition a=%s mu=%s: left side at the certified mode %s ; solutions of the published quartic (N+1=2) with decay at infinity: %s'%(a,mu,nstr(cond(a_,m_,w),8),', '.join(nstr(z,8) for z in Z)))
a_=mpf('0.99'); w=a_/2; print('polynomial condition a=0.99, N+1=2: real solution at mu=%s with w=a/2=%s'%(nstr(sqrt(2*w*w+2-2*sqrt(w*w+1)),8),nstr(w,4)))
cf=json.load(open(HERE+'/data/nu_ref.json'))['cf']                                                                                     # 5 small masses, program W
for mu in ('0.1','0.07','0.05','0.035','0.025','0.0125','0.00625'):
    a='0.9'; af=.9; b=math.sqrt(1-af*af); t=af/(1+b); m=float(mu); nu=sum(q*m**(2*i)*t**j for i,r in enumerate(cf) for j,q in enumerate(r)); k=2*m*m/(nu+math.sqrt(nu*nu+8*m*m)); w=math.sqrt(k*(nu+k))
    D=m**9*(af-2*m*(1+b))/48*(b*b+(af-2*m*(1+b))**2); dig=int(22-math.log10(D)); ctx.dps=dig+35; ba=(1-arb(a)**2).sqrt(); ma=arb(mu); g=W.grid(k,b,dig); s=k**3
    z=W.secant(ba,ma,acb(w),1,g,tol=arb(10)**(-dig),dw=s*1e-6); im=float(z.imag.mid()); ok=W.certify(ba,ma,z,1,g,arb(s)*arb('1e-6'),arb(s)*arb('1e-14'),arb(im)*arb('1e-8'))[0]; bad+=not ok
    print('small mass a=0.9 mu=%s: rate %.6e (certified to 1e-8 relative: %s), rate / Detweiler with factor 1/2 = %.4f'%(mu,im,ok,im/D),flush=True)
print('RESULT compare %s'%('FAIL' if bad else 'OK'))
