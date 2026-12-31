"""Controls: discs that contain an eigenvalue must FAIL (rotation 0 at n=0, translation i om at n=1, meander mode near -.1574-.0645i at n=1); one ordinary disc must pass."""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from box import *
pot=Pot(sys.argv[1]); good=True
for n,l0,t,want in ((0,0.,.01,False),(1,0.,.01,False),(1,-.1574-.0645j,.01,False),(5,-.05,.05,True)):
    ok,f=Core(pot,n,32,.8,36.,43.).run(l0,[t],ka2=.6); good&=(ok[0]==want); print("n",n,"lam0",l0,"t",t,"certificate",ok[0],"expected",want,f)
print("RESULT control: %s"%("PASS" if good else "FAIL"))
