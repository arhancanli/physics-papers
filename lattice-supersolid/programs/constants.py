"""The numbers in the proofs of Theorem 1.2 (large spin) and Theorem 1.3 (high dimension), in Arb ball arithmetic. Every inequality used in
the text is asserted for the whole ball.                                                                      usage: constants.py"""
import sys
from flint import arb, fmpq, ctx
ctx.prec=120
Q=lambda a,b=1: arb(fmpq(a,b))
ok=True
def need(text,x,rel,y):
    global ok
    y=arb(y) if not isinstance(y,arb) else y; t=bool(x<y) if rel=='<' else bool(x>y); ok&=t; print('  %-58s %s %s %s'%(text,x.str(8,radius=False),rel,y.str(8,radius=False)),'' if t else '   FALSE'); return t
print('Watson integral, d=3'); pi=arb.pi(); g=lambda a: Q(a,24).gamma(); w3=3*arb(6).sqrt()/(96*pi**3)*g(1)*g(5)*g(7)*g(11); need('mean of 1/(1-gamma)',w3,'<',Q(15164,10000)); need('mean of 1/(1-gamma)',w3,'>',Q(15163,10000)); G=Q(15164,10000)
def large_spin(S,kappa=3):
    m2=Q(1,2); sg=(S+1)/S; delta=((1/(2*Q(kappa))+2*(1-m2))/S).sqrt(); W=kappa*(S*S*(Q(9,10)*(sg+m2)**2-2*m2*sg)+sg); Jz=(S*(S+1)).sqrt()/2*G.sqrt()
    s=S*(S+1)+S*S; Jx=((W*G+3*s*(2*G-1))/24).sqrt(); lz=S*S*(m2-delta); lx=S*(S+1)-S*S*(m2+delta); print('  S=%s: delta %s W %s J_z %s 2J_x %s totals %s, %s r_z %s r_x %s'%tuple(x.str(5,radius=False) for x in (S,delta,W,Jz,2*Jx,lz,lx,Jz/lz,2*Jx/lx))); return Jz/lz+2*Jx/lx
print('Theorem 1.2, d=3, kappa=3, m0^2=1/2'); need('r at S=11',large_spin(Q(11)),'<',Q(94,100)); r=large_spin(Q(10)); t=bool(r>1); ok&=t; print('  control: S=10 must not pass, r = %s'%r.str(5,radius=False),'(refused)' if t else 'ACCEPTED: PROGRAM IS WRONG')
print('Theorem 1.3, S=3/2, j=1/5, v=19/20'); j,v=Q(1,5),Q(19,20)
p=(6,26,11,1); N=sum(x*x for x in p); s3=arb(3).sqrt(); x=(p[0]*p[1]*s3+2*p[1]*p[2]+p[2]*p[3]*s3)/N; z=Q(3*(36-1)+(676-121),2*N); n2=Q(9*(36+1)+(676+121),4*N)
e=n2-j*x*x-v*z*z; need('energy of the vector (6,26,11,1)',e,'<',Q(-2329,100000)); s7=arb(7).sqrt(); low=(Q(5,4)-Q(11,4)/s7)-(1+2/s7)**2/(4*(5-4/s7)); need('lower bound for e(j,0)',low,'>',Q(-104,10000)); need('e(0,v)=(1-v)/4',(1-v)/4,'>',Q(1249,100000))
def high_d(d):
    M=(G/(4*d)).sqrt(); cm=(Q(1289,100000)-Q(3521,1000)/d)/v; am=(Q(125,10000)+Q(2329,100000))/j; Iz=(j*Q(15,4)*2/(4*v)).sqrt()*M; Ix=((3+j*Q(15,4)+2*v*Q(9,4)+v*Q(15,4)+2*j*Q(9,4))/(8*j)).sqrt()*M
    print('  d=%d: c_min %s a_min %s I_z %s 2I_x %s'%((d,)+tuple(x.str(5,radius=False) for x in (cm,am,Iz,2*Ix)))); return Iz/cm+2*Ix/am
need('-0.0104(1+2/d)-7/(2d)+0.02329 >= 0.01289-3.521/d: 2*0.0104+3.5',Q(208,10000)+Q(7,2),'<',Q(3521,1000)); need('r at d=3000',high_d(3000),'<',Q(93,100)); r=high_d(2000); t=bool(r>1); ok&=t; print('  control: d=2000 must not pass, r = %s'%r.str(5,radius=False),'(refused)' if t else 'ACCEPTED: PROGRAM IS WRONG')
print('RESULT constants:','VERIFIED' if ok else 'FAILED'); sys.exit(0 if ok else 1)
