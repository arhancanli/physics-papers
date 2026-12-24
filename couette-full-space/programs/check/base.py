"""Check program, common part: box, Reynolds number, the four symmetry classes, stored fields. The matrix elements (core.py, op2.py) were written for the check of the companion paper; here with another box, all classes and a wider band of the tail form.
Nothing is imported from programs 1 and 2; only stored numbers (flow, modes) and the witness S are read."""
import sys,os,math,time,json,numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import core,op2
from core import *
import scipy.linalg as sl
from scipy.linalg.blas import dsyrk
al,ga=1.,1.75;RE=170.;DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','data','');CLS=dict(SSS=(1,1),AAS=(1,-1),ASA=(-1,-1),SAA=(-1,1))      # (sign under inversion s3, sign under shift-reflection s1)
MU=dict(SSS=[-7.791502565382],ASA=[0.,1.547421775894],SAA=[0.,2.366033737493],AAS=[]);THE=dict(SSS=[2869.],ASA=[11826.,13501.],SAA=[16782.,12044.],AAS=[])
pr,chk,gramT,gam,ND,UP=[op2.__dict__[k] for k in ('pr','chk','gramT','gam','ND','UP')];T0=time.time();note=lambda *a:pr(*a,'%.0fs %.0fMB'%(time.time()-T0,mem()))
def makeXZ(si,ss):
    """types (0 cos, 1 sin) of the potential. v = phi_j X Z is multiplied by (-1)^(l+n) (cos) or -(-1)^(l+n) (sin in z) under s1, and by -(-1)^(j+X+Z) under s3; toroidal u = psi_j X Z'/k, psi_j has parity j+1; mean flow u (ss=1) or w (ss=-1)"""
    def XZ(ty,l,n,j):
        if l+n==0: return (0,0) if ty==1 and ((j+1)%2==1)==(si>0) else None
        q=(l+n)%2
        if ty==0: Z=q if ss>0 else 1-q; X=(j+Z+(1 if si>0 else 0))%2
        else: Z=1-q if ss>0 else q; X=(j+Z+(1 if si>0 else 0))%2
        return None if (X and l==0) or (Z and n==0) else (X,Z)
    return XZ
def setclass(c):
    si,ss=CLS[c];XZc=makeXZ(si,ss);op2.XZ=XZc;op2.hat=lambda ty,l,n,t,s,r:core.hat(ty,l,n,t,s,r) if l+n else ([(1.+0j,0),None,None] if ss>0 else [None,None,(1.+0j,0)]);return XZc
def field(f,row=None):
    d=np.load(DATA+f);x=d['x'] if row is None else d['x'][row];return {tuple(int(q) for q in k):float(v) for k,v in zip(d['idx'],x) if v!=0}
SOL=field('sol.npz');XB=makeXZ(1,1);assert all(XB(*k) is not None and XB(*k)==core.XZ(*k) for k in SOL)        # the flow is in the class SSS
op2.load=lambda path:(RE,SOL)
def l2(S,ty,js,l,n,ab=False): F=abs(S.Ff) if ab else S.Ff;return gramT(ty,js,l,n,F,S.wf,np.ones(len(S.wf)))
