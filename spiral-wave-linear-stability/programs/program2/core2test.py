"""Short test of the extensions of core2.py: borders (n=0,1: eigenvalue inside the disc) and n=96..139 with the complete disc. usage: core2test.py SOL BORDERS"""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from core2 import *
bg=Background(sys.argv[1]); z=np.load(sys.argv[2]); ok=True
for n,l0,t in ((0,0j,.028),(1,0j,.028),(1,-.1-.06j,.028)):
    co=Core2(bg); co.setn(n); a=co.run(l0,[t],ka2=.4)[0][0] if n==0 or l0==0 else None; o=[]; t0=time.time()
    for p in ("phi_","g_"): A=np.array([z[p+b].ravel() for b in (["a0"] if n==0 else ["a1","a2"])]).T; q,_=np.linalg.qr(A); o.append(q.T.reshape(A.shape[1],-1,12))
    co.border=(o[1],o[0],8.); r=[]
    for sw in (0.,.03,.3): co.swt=sw; r.append(co.run(l0,[t],ka2=.4)[0][0])
    print("n",n,"lam0",l0,"without borders",a,"with borders, swt 0,.03,.3:",r,"%.0f s"%(time.time()-t0),flush=True); ok&=(not a) and r[0] and r[1] and not r[2]
for n in (96,118,139):
    co=Core2(bg); co.setn(n,False); rin=max(2.,np.floor(2*(n/4.9-6))/2); co.c0=max(i for i,q in enumerate(co.cells) if q[0]<=rin+1e-9); t0=time.time(); r=co.run(-.1+.2j,[.15,.2,.3,.4]); print("n",n,"from r=%.2f"%co.cells[co.c0][0],r,"%.0f s"%(time.time()-t0),flush=True); ok&=bool(r[0][1])
print("RESULT core2test: %s"%("PASS" if ok else "FAIL"))
