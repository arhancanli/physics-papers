"""PROGRAM 1, counting, first step (31 Dec 2026; the solver of smat3.py unchanged, its last part is now arrays1.py, count1.py): x_i=(y_i,s_i), numerical solutions of B(lam_i)x=(0,c), B(lam)(y,s)=(P(lam)y-sum s_i g_i, 8<phi_i,y>), at m Leja points lam_i of the edge of Omega_n; one file for each node: s, residual norm r, error d of the border rows, coefficients.
usage: smat4.py POTS BORDERS n M m STEM I0 I1 : the nodes I0<=i<I1 (several processes with the same STEM); files that exist are kept"""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from arrays1 import *
pot=Pot(sys.argv[1]); n,M,m=map(int,sys.argv[3:6]); t0=time.time(); bo=[np.pad(x,((0,0),(M-32,M-32),(0,0))) for x in borders(sys.argv[2],n)]; co=Core(pot,n,M,.8,36.,43.,border=bo,wphi=8.); print(co.bind(),flush=True); nodes=nodes_of(n,m); i0,i1=map(int,sys.argv[7:9]); worst=0.
for i in range(i0,i1):
    l=nodes[i]; f="%s.%02d.npz"%(sys.argv[6],i)
    if not os.path.exists(f):
        t1=time.time(); s,_,d,x=smatrix(co,l,True,sys.argv[6]+"_%d"%i0); r=residual(co,l,x); np.savez(f+".tmp.npz",l=l,s=s,r=r,d=d,**{"x%03d"%q:v for q,v in enumerate(x)}); os.replace(f+".tmp.npz",f); print("node %d %.4f%+.4fi residual %s, |8phi y-8c|/8 %.0e, S %s  %.0f s"%(i,l.real,l.imag,r,d,np.round(s,3).tolist(),time.time()-t1),flush=True)
    worst=max(worst,np.load(f)["r"].max())
print("RESULT smat4 n=%d nodes %d..%d of %d: largest residual %.1e, %.0f s: %s"%(n,i0,i1-1,m,worst,time.time()-t0,"PASS" if worst<1e-3 else "FAIL"))
