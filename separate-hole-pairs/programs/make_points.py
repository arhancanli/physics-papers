# corner points (J, V, lam, us, ut); last two lines: slopes for J to infinity (first entry -1, second entry v=V/J)
import sys,os;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from points_solve import solve
G=[(J,round(v*J,6)) for J in (9,10,11,14,20,32,60) for v in (.36,.46)]
S=[solve(J,V,1.03) for J,V in G];lm=max(S[-1][0],S[-2][0])
for (J,V),(l,s,t) in zip(G,S): print(J,V,"%.8f %.6f %.6f"%((lm if J==60 else l)+2e-7,s-1e-6,t-1e-6))
r=1-2**-.5
for v in (.36,.46): print(-1,v,0,"%.7f %.7f"%(1.5-.5*v-1e-6,1.5-r*v-1e-6))
