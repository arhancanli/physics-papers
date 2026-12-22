"""Appendix A of the paper, x=1: the three sets of certified lower bounds for eps_P (programs A, B, C) against the functional W(P) computed with the
charging rule as printed in the appendix (order of the triangles by distance only; weights_2.py). Prints L' = max W/eps and c' = min eps/((9/2)n_v+(3/2)n_d),
and re-derives the scalar constants of the appendix. Needs the output of contents_a.py, contents_b.py, contents_c.py."""
import sys, os, warnings; warnings.simplefilter("ignore"); sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sys, os, json, math, io, contextlib
sys.dont_write_bytecode=True; H=os.path.dirname(os.path.abspath(__file__))
import numpy as np, weights_2 as RW
from common_c import canon, INNER
with contextlib.redirect_stdout(io.StringIO()): W,LS=RW.build(True)
rd=lambda n:{canon(json.loads(k)[:9],json.loads(k)[9]):v[2] for k,v in json.load(open(H+'/data/contents_%s.json'%n)).items()}
A,B=rd('a'),rd('b'); C={}
for f in ('contents_c.jsonl','contents_c_fine.jsonl'):
    for l in open(H+'/data/'+f): k,r=json.loads(l); C[tuple(k)]=max(C.get(tuple(k),-9),r[1])
U=(1,)*9+(1,); nd=lambda k:sum(k[a]!=k[b] for a,b in INNER); nv=lambda k:int(k[9]<0); K=[k for k in W if k!=U]; wt=lambda k:4.5*nv(k)+1.5*nd(k)
print("classes",len(W),len(A),len(B),len(C),"; W(uniform)=%.3f; lam_4=%.4f"%(W[U],LS)); assert set(W)==set(A)==set(B)==set(C)
for n,E in (('A',A),('B',B),('C',C)):
    r=max((W[k]/E[k],k) for k in K); c=min((E[k]/wt(k),k) for k in K)
    print("program %s: smallest eps %.5f; L'=max W/eps=%.1f at (n_v,n_d)=(%d,%d); c'=%.5f at (%d,%d); uniform content %.4f"%(n,min(E[k] for k in K),r[0],nv(r[1]),nd(r[1]),c[0],nv(c[1]),nd(c[1]),E[U]))
sh=sorted(K,key=lambda k:-W[k]/A[k])[:3]+sorted(K,key=lambda k:A[k]/wt(k))[:3]+[k for k in K if (nv(k),nd(k)) in ((1,0),(0,1))]
for k in dict.fromkeys(sh): print("  (n_v,n_d)=(%d,%d) eps A %.4f B %.4f C %.4f  W %.2f"%(nv(k),nd(k),A[k],B[k],C[k],W[k]),k)
fl=lambda z,n=4:math.floor(z*10**n)/10**n; ce=lambda z,n=2:math.ceil(z*10**n)/10**n
for k in (min((k for k in K if (nv(k),nd(k))==(1,2)),key=lambda k:A[k]),min((k for k in K),key=lambda k:B[k]/wt(k)),next(k for k in K if (nv(k),nd(k))==(1,0)),min((k for k in K if (nv(k),nd(k))==(0,1)),key=lambda k:A[k])):
    print("ROW $(%d,%d)$ & $%.4f$ & $%.4f$ & $%.4f$ & $%.2f$"%(nv(k),nd(k),fl(A[k]),fl(B[k]),fl(C[k]),ce(W[k])),k)
print("LAST max J/eps rounded up:",[ce(max(W[k]/E[k] for k in K),1) for E in (A,B,C)]," min eps/weight rounded down:",[fl(min(E[k]/wt(k) for k in K),5) for E in (A,B,C)])
lam24=RW.lam[12]; R0=2*3**.5+2; g=.82; eta=math.acosh((R0*R0+g*g)/(R0*R0-g*g)); d0=2.5
print("lam_24=%.6f eta=%.4f; tau_L <= pref*(L1L2/L)exp(-rate L): pref=%.2f rate=%.4f"%(lam24,eta,1.5*math.pi*4*lam24*math.exp(eta*(24+d0)),eta*3**.5))
k=1e-3; print("108k^2/(1-2k)=%.6f; (2/9)(0.08165-0.00011)-0.0078=%.5f; eta(k)=%.4e; 6 sqrt3 k=%.4f"%(108*k*k/(1-2*k),2/9*(.08165-.00011)-.0078,24*k*k/(1-2*k),6*3**.5*k))
print("stability, x=1: alpha from beta_n %.5f, from G_n %.5f"%(math.log((1-g*g/4/R0**2)/(1-g*g/R0**2))/4,-math.log(1-g*g/4/R0**2)/4))
