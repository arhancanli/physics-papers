"""Upper bound for the integral I_2 of the paper, PROGRAM B: density of states of gamma=(cos a+cos b)/2, in balls (Arb).
With gamma=1-t^2:  I_2 = int_0^1 2 sqrt(2-t^2) (1-t^2) (2/pi^2) K(m) dt,  m=1-(1-t^2)^2, K the complete elliptic integral.  sqrt(2-t^2)(1-t^2) falls and K rises on [0,1],
so each factor is bounded by its value at one end of a cell.  Last cell: c K(1-c^2) <= c (pi/log 16) log(4/c), which increases in c for c<4/e."""
from flint import arb, acb, ctx
ctx.prec=80; N=20000; tot=arb(0); low=arb(0); pi=arb.pi(); K=lambda m: acb(m).elliptic_k().real; Kp=K(arb(0))
for i in range(N):
    a=arb(i)/N; b=arb(i+1)/N; c0=1-a*a; c1=1-b*b
    if i<N-1: Kb=K(1-c1*c1); tot+=(2-a*a).sqrt()*c0*Kb; low+=(2-b*b).sqrt()*c1*Kp; Kp=Kb
    else: tot+=(2-a*a).sqrt()*c0*(pi/arb(16).log())*(4/c0).log()
f=4/(pi*pi)/N; print("B: %s <= I_2 <= %s"%((low*f).str(9),(tot*f).str(9))); assert tot*f<arb("0.6470"); print("RESULT INT2 B OK: I_2<0.6470")
