"""Order of the magnet of pairs, program 2: integers with directed rounding, larger cells at the singular point; shares no code with infrared_a.py.
equal N          |  layers N LOG : checks the boxes and weights in the log of infrared_a.py"""
import sys, re, numpy as np
from fractions import Fraction as Fr
from math import cos, pi, isqrt, floor, ceil
Q=1<<24                                       # fixed point; all arrays int64
def table(n):
    up=[Q]+[min(Q,floor(cos(pi*k/n)*Q)+2) for k in range(1,n+1)]; dn=[Q]+[max(-Q,floor(cos(pi*k/n)*Q)-1) for k in range(1,n+1)]
    return np.array(up[:-1],np.int64),np.array(dn[1:],np.int64)      # upper bound of cos on the cell, lower bound
cdiv=lambda a,b:-((-a)//b)
def linear(n,s,wx,wz,x,j1,j2):
    """integers: returns Fractions (c0,vx,vz): int f*.5 sqrt(C/E) <= c0+vx rx+vz rz ; weights (wx,wx,wz)"""
    cu,cl=table(n); K=np.maximum(2*(Q+cu),Q-cl); q=lambda t:Fr(t).limit_denominator(10**6); s,wx,wz,j1,j2=map(q,(s,wx,wz,j1,j2)); D=10**6
    I=lambda t,upw: (ceil(t*Q) if upw else floor(t*Q))
    sI,wxI,wzI,j1I,j2I=I(s,1),I(wx,1),I(wz,1),I(j1,0),I(j2,1); vx=vz=c0=0; mult=2*np.triu(np.ones((n,n),np.int64))-np.eye(n,dtype=np.int64)
    A=Q-cu; m=2
    for iz in range(n):
        f=sI+cdiv(wxI*(cu[:,None]+cu[None,:]),Q)+cdiv(wzI*cu[iz],Q); f=np.maximum(f,0); E=A[:,None]+A[None,:]+(j1I*A[iz])//Q; C1=K[:,None]+K[None,:]; C2=int(cdiv(j2I*int(K[iz]),Q))
        mu=mult.copy()
        if iz<m: mu[:m,:m]=0; E[:m,:m]=np.maximum(E[:m,:m],1)
        k=np.sqrt((float(x[0])*C1+float(x[1])*C2)/np.maximum(E,1)); kI=np.maximum((k*(1<<12)).astype(np.int64),1)      # any positive k is allowed
        # f C/(4 k E): units Q ; f<=8Q, C<=8Q -> f*C <= 2^54 ok
        den=(4*kI*E)>>12; den=np.maximum(den,1)
        vx+=int((mu*cdiv(f*C1,den)).sum()); vz+=int((mu*cdiv(f*C2,den)).sum()); c0+=int((mu*cdiv(f*kI,4<<12)).sum())
    N3=n**3*Q; c0,vx,vz=Fr(c0,N3),Fr(vx,N3),Fr(vz,N3)
    d2=Fr(22,7)**2*m*m/n**2; e0=min(Fr(1),j1)/2*(1-d2/12); f0=s+2*wx+wz; Cm=Fr(x[0]).limit_denominator(10**6)*8+Fr(x[1]).limit_denominator(10**6)*j2*4; k0=Fr(float(Cm/e0)**.5).limit_denominator(10**6)
    J=Fr(3)*d2/4/Fr(333,106)**2                      # (1/pi^3) * (pi/2)*(3 d^2)/2, pi^2 >= (333/106)^2
    return c0+f0*k0/4*J, vx+f0*8/e0/(4*k0)*J, vz+f0*j2*4/e0/(4*k0)*J
n=int(sys.argv[2])
if sys.argv[1]=='equal':
    s=Fr(9,20); c0,vx,vz=linear(n,3*s,1,1,(1/12,1/12),1,1); I=float((c0+(vx+vz)/12)/3)*12**.5+1e-9
    cu,_=table(n); t=0; sI=ceil(s*Q)
    for iz in range(n):
        S3=cu[:,None]+cu[None,:]+cu[iz]; f=np.maximum(sI+cdiv(S3,3),0); E=2*(3*Q-S3)
        if iz<2: f[:2,:2]=0; E[:2,:2]=1
        t+=int(cdiv(f*(1<<20),np.maximum(E,1)).sum())
    d2=Fr(22,7)**2*4/n**2; W=float(Fr(t,(1<<20)*n**3))+float((1+s)/(1-d2/12)*Fr(11,7))*(3*float(d2))**.5/31.0062+1e-9      # cells at the origin: int 1/|p|^2 over an octant of radius sqrt3 d is (pi/2) sqrt3 d ; pi^3 > 31.0062
    def m2(tau): r=(.25-tau*.6932/3)/3; t=max(r**.5,I/2); return 2/1.45*(.1125+t*t-t*I-tau*W)-1e-9
    print('I(9/20) <= %.5f, W(9/20) <= %.5f ; m^2 >= %.5f at T=0, %.5f at tau=1/20'%(I,W,m2(0),m2(.05))); assert m2(0)>.037 and m2(.05)>.022; print('RESULT EQUAL OK')
else:
    worst=9; last=None; first=None; cnt=0
    for l in open(sys.argv[3]):
        g=re.match(r'j in \[([\d.]+),([\d.]+)\] weights s=([\d.]+) w=([\d.]+) x=\(([\d.]+),([\d.]+)\)',l)
        if not g: continue
        j1,j2,s,w,x1,x2=map(float,g.groups()); 
        if last is not None and j1>last: raise SystemExit('NOT PROVED: no interval between j = %s and %s'%(last,j1))
        first=j1 if first is None else first; last=j2; j1-=1e-5; j2+=1e-5
        c0,vx,vz=linear(n,s,1,w,(x1,x2),j1,j2); J1,J2,S,Wz=map(lambda t:Fr(t).limit_denominator(10**6),(j1,j2,s,w)); a,b=2-vx,Wz-vz; R=(2+J1)/12; q4=Fr(1,4)
        P=[(p,r) for p in (0,q4) for r in (0,q4) if 2*p+J2*r>=R]
        for p in (0,q4):
            r=(R-2*p)/J2; P+= [(p,r)] if 0<=r<=q4 else []
            r=(R-J2*p)/2; P+= [(r,p)] if 0<=r<=q4 else []
        v=float(2*(S/4-c0+min(a*p+b*r for p,r in P))/(S+2+Wz)); worst=min(worst,v); cnt+=1
        if v<=0: print('NOT PROVED',j1,v); sys.exit(1)
    print('RESULT LAYERS OK: %d boxes without a gap for j in [%s, %s], smallest bound %.5f'%(cnt,first,last,worst))
