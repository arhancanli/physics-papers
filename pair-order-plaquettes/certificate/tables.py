"""Prints Tables 1 and 2 of the paper from the logs of verify.sh, and the constants that are derived from them.   usage: python3 tables.py LOGDIR
It stops if programs A and B disagree, that is if their proved intervals do not overlap.  F_3, tau_0, theta and K_3 are bounded in ball arithmetic (Arb).
A printed decimal of v0, J0, Delta, nu0, c_Phi is right up to one unit of the last digit for both proved intervals; lower bounds are rounded down."""
import re, os, sys
from fractions import Fraction as Fr
from math import floor
import numpy as np
from flint import arb, ctx, fmpq
ctx.prec=200; L=sys.argv[1]; q=lambda a,b=1: arb(fmpq(a,b)); num=r'(-?[\d.]+(?:e[+-]\d+)?)'; lo=lambda x:float(x.lower())
def log(n): return open(os.path.join(L,n+'.log')).read()
def grab(p,t): return tuple(float(x) for x in re.search(p,t).groups())
def down(x,k): return floor(x*10**k*(1-1e-13))/10**k                          # lower bound with k decimals
for n in ('d3_a','d3_b','d2_a','d2_b'): assert ' OK: I_' in log('integral_'+n)
I3=q(354,1000); I2=q(647,1000); ln2=arb(2).log()
# K_3 <= 0.6507 as in Appendix C, with Watson's integral W = 6^(1/2)/(32 pi^3) Gamma(1/24) Gamma(5/24) Gamma(7/24) Gamma(11/24)
W=arb(6).sqrt()/(32*arb.pi()**3)*q(1,24).gamma()*q(5,24).gamma()*q(7,24).gamma()*q(11,24).gamma(); y=q(34,100); m2=q(1,6); m4=q(5,72)
M1=(y**2*(1+2*y)+(1+2*y+3*y**2)*m2-m4)/(2*y*(1+y)**2); av=(m2-2*(1+y)*M1+y**2+4*y+2)/(2*(1+y)**2); K3=W-q(1,2)-av/2
assert M1<q(37885,100000) and av>q(7314,10000) and K3<q(6507,10000); print("W = %s   E|gamma| <= %s   average >= %s   K_3 <= %s"%(W.str(10),M1.str(8),av.str(8),K3.str(8))); K3=q(6507,10000)
def F(D,t,I=I3): r=(q(1,4)-ln2*t/3)/(2+D); return r-((1+D)*r).sqrt()*I/2-t*K3/6
def tau0(D,I=I3):                                                              # a number below the smallest zero
    a,b=0,2**40
    while b-a>1:
        m=(a+b)//2; a,b=(m,b) if F(D,q(m,2**41),I)>0 else (a,m)
    return a/2**41
H=q(3991,10000); t1=tau0(arb(1)); h1=tau0(arb(1),H)
print("Delta=1: F_3 >= %.4f, 4 tau_0 >= %.4f; with the bound I_3 <= 0.3991 by hand: F_3 >= %.4f, 4 tau_0 >= %.3f"%(down(lo(F(arb(1),arb(0))),4),down(4*t1,4),down(lo(F(arb(1),arb(0),H)),4),down(4*h1,3))); assert 4*t1>0.292 and 4*h1>0.050
z=q(12445,100000); assert (1+z)*(2+z)*I2*I2<1; print("(1+Delta)(2+Delta) I_2^2 < 1 for Delta = 0.12445")
def two(p,n):
    t=log('row%d_%s'%(n,p)); assert 'RESULT %s OK'%p.upper() in t,(p,n)
    return dict(v=grab(r'v0=%s \+- %s'%(num,num),t),G=grab(r'Gamma>=%s'%num,t)[0],J=grab(r'J0 = %s \+- %s'%(num,num),t),D=grab(r'%s < Delta < %s'%(num,num),t),n=grab(r'nu0\(d=3\) = %s \+- %s'%(num,num),t),c=grab(r'c_Phi = %s \+- %s'%(num,num),t),r=re.search(r"U=(\S+) t'=(\S+) Gamma",t).groups())
def dig(a,b,k):                                                                # at most k decimals, as many as are right for both intervals
    while k>0:
        s='%.*f'%(k,b[0])
        if all(abs(float(s)-x)+e<10.0**-k for x,e in (a,b)): return s
        k-=1
    raise AssertionError((a,b))
print("\nTable 1\n    U      t'       v0  Gamma>=       J0   Delta   F_3>=      nu0   c_Phi c_Phi F_3^(1/2)>= theta")
for n in range(1,11):
    a,b=two('a',n),two('b',n); assert a['r']==b['r']
    for k in 'vJnc': assert abs(a[k][0]-b[k][0])<=a[k][1]+b[k][1]+2e-8,(n,k)
    assert max(a['D'][0],b['D'][0])<=min(a['D'][1],b['D'][1]); G=min(a['G'],b['G']); mid=lambda x:(sum(x['D'])/2,(x['D'][1]-x['D'][0])/2); D=max(a['D'][1],b['D'][1]); assert D<1
    J=dig(a['J'],b['J'],2 if b['J'][0]>1000 else 3 if b['J'][0]>100 else 4); De=dig(mid(a),mid(b),4); f=down(lo(F(arb(D),arb(0))),4)
    th=down(tau0(arb(De)+q(1,10**4))*(float(J)-10.0**-len(J.split('.')[1])),1); assert f>0 and th>0          # theta follows from the printed decimals of J0 and Delta
    print("%5s %7s %8s %.6f %8s %7s %.4f %8s %7s %.2f %.1f"%('%g'%Fr(a['r'][0]),a['r'][1],dig(a['v'],b['v'],6),G,J,De,f,dig(a['n'],b['n'],2),dig(a['c'],b['c'],4),down(f**.5*(b['c'][0]-b['c'][1]),2),th))
print("\nTable 2, and the limit t'->0 of Delta for the array of 16 plaquettes with contacts on the rim (two methods)\n  U Gamma0>=   |d0|       x0       w0  J0^(1)  Delta0 |      y0  limit of Delta"); d=[]
for n,U in enumerate((.5,1,1.5,2,2.5,3,3.5,4,4.5),1):
    s=log('one%d_a'%n); t=log('one%d_b'%n); assert 'RESULT A OK' in s and 'RESULT B OK' in t; A={}; B={}
    for k in ('|d0|','x0','y0','w0','J0','Delta0'):
        m,r=re.search(r' %s=\[([\d.]+) \+/- ([\d.e+-]+)\]'%re.escape(k),s).groups(); A[k]=arb(m,r); B[k]=grab(r' %s=%s'%(re.escape(k),num),t)[0]; assert float(r)<5e-7 and abs(float(m)-B[k])<=float(r)+2e-8*max(1,B[k]),(U,k)
    G=min(grab(r'Gamma0>=%s'%num,s)[0],grab(r'Gamma0>=%s'%num,t)[0])
    # A: one-pair problem in the symmetric sector (corner, edge, centre) in balls; B: 16x16 matrix in double precision
    u=-A['y0']/A['x0']; r2=arb(2).sqrt(); e=(2*u,3*u-1,4*u-2); w=np.linalg.eigvalsh(np.array([[float(e[0]),-2**.5,0],[-2**.5,float(e[1]),-2**.5],[0,-2**.5,float(e[2])]]))[0]
    det=lambda x:(e[0]-x)*(e[1]-x)*(e[2]-x)-2*(e[0]-x)-2*(e[2]-x); assert det(arb(w-1e-7))>0 and det(arb(w+1e-7))<0
    x=arb(w,1.0000001e-7); y1=(e[0]-x)/r2; z1=y1*r2/(e[2]-x); nn=1+y1*y1+z1*z1; pc=1/nn/4; pe=y1*y1/nn/8; dA=A['Delta0']*(8*pe*pe+4*pc*pc)/(8*pe+4*pc)
    S=[(i,j) for i in range(4) for j in range(4)]; M=np.array([[1. if abs(a[0]-b[0])+abs(a[1]-b[1])==1 else 0. for b in S] for a in S]); psi=np.linalg.eigh(-B['x0']*M-B['y0']*np.diag(M.sum(1)))[1][:,0]**2
    rim=np.array([0 in a or 3 in a for a in S]); dB=B['Delta0']*(psi[rim]**2).sum()/psi[rim].sum(); assert abs(float(dA)-dB)<1e-5 and dA>q(358,10000) and dA<q(364,10000) and rim.sum()==12; d.append(B['Delta0'])
    print("%3g %.6f %.4f %8.4f %8.4f %9.4f %.5f | %8.4f %.5f"%(U,G,B['|d0|'],B['x0'],B['w0'],B['J0'],B['Delta0'],B['y0'],dB))
assert 1.2194<=min(d) and max(d)<=1.2431; print("\nRESULT TABLES OK")
