# Program 1, three-body part: end pieces of the momentum range: all q>=q0 at once (norm of the whole operator), and the region of radii below r0 for the first interval
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from p1_errors import *
sy=Sys(); rl=Real(sy); ev=Env(sy,.5)
for r0 in (1e-4,): print('r0',r0,'inner error q in [0,.003] %.4f'%inner_error(sy,rl,ev,r0,0.,.003),flush=True)
for q0 in [float(z) for z in sys.argv[1:]]: v=large_q(sy,rl,ev,q0); print('RESULT ABOVE %g norm bound %.4f'%(q0,v+1e-4),'OK' if v+1e-4<1 else 'FAIL','MB %.0f'%(__import__('resource').getrusage(0).ru_maxrss/1e6),flush=True)
