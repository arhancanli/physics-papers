"""Compares the logs with the numbers printed in the paper and tries six false statements that must be refused."""
import sys,re,os,numpy as np
from window import *; from spinorbit import gap,Kso
O=sys.argv[1]; L=lambda n: open(os.path.join(O,n+'.log')).read(); bad=0
def inside(K,S,R=1.,tol=2e-4): return W(Yinv(S),R)-tol<=K<=W(S,R)+tol
def ok(n,c):
    global bad; bad+=not c; print(("ok   " if c else "FAIL ")+n)
E=[tuple(map(float,l.split()[1:])) for l in L('eliashberg').splitlines() if l.startswith('E ')]
for t in (.3,.5,.7,.9): ok("uniform gap t=%.1f on the lower edge"%t,abs(ys(gap(t)**2)[0]-Yinv(ys(gap(t)**2)[1]))<1e-5)
ok("slope",abs((1-ys(1e-3)[0])/(1-ys(1e-3)[1])-SLOPE)<1e-3); ok("1.187",abs(C0-1.18657)<1e-5)
ok("strong coupling: K <= W_R(S) at all %d points"%len(E),all(e[5]<=e[7] for e in E)); q=[e for e in E if e[0]==40 and e[1]==2]; ok("K/S at lambda 2, .55 T_c near 1.36",abs(q[0][5]/q[0][6]-1.36)<.03); ok("largest K-S near .10",abs(max(e[5]-e[6] for e in E)-.10)<.005)
ok("crossing rates .055 .31 .67",[round(float(x),2) for x in re.findall(r"b = ([\d.]+) T_c",L('spinorbit'))][:3]==[.06,.31,.67] or [round(float(x),2) for x in re.findall(r"b = ([\d.]+) T_c",L('spinorbit'))][:3]==[.05,.31,.67])
ok("data: balance",'Ba 1.010, Na 0.960' in L('data')); ok("data: 36 points, one above, none below",'R = 1: 36 points, above 1, below 0' in L('data')); ok("data: the published zero of Na fails for every R tried",min(int(x) for x in re.findall(r'outside (\d+) of 12',L('data')))>=6)
v=gap(.5)**2; y,s=ys(v); e2=[e for e in E if e[1]==2 and e[4]==.78][0]; e3=[e for e in E if e[1]==3 and e[4]==.78][0]
for n,c in (("spin-orbit rate 3 T_c inside the window",inside(Kso(v,6.),s)),("lambda 2 inside the window of R = 1",inside(e2[5],e2[6])),("lambda 3 above the lower side with R = 1/(1+lambda)",e3[5]>=e3[8]),("triplet with d perpendicular to the field inside",inside(1.,s)),
  ("hyperfine couplings of opposite sign inside",inside(1.5*ys(25.)[0]-.5*ys(1.)[0],.5*ys(25.)[1]+.5*ys(1.)[1])),("slope 1.30",abs((1-ys(1e-3)[0])/(1-ys(1e-3)[1])-1.30)<1e-2)): bad+=bool(c); print("CONTROL %s: %s"%(n,"ACCEPTED" if c else "refused"))
print("RESULT ok" if not bad else "RESULT FAIL")
