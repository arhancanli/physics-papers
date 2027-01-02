# half.py U1 c : program A for Section 8 of the paper (U >= U1, all at once). b = cU. Floor G = const/U.
import sys,os,math,importlib.util,numpy as np
from flint import arb
D=os.path.dirname(os.path.abspath(__file__)); s=importlib.util.spec_from_file_location('sp',os.path.join(D,'spectral.py')); A=importlib.util.module_from_spec(s); s.loader.exec_module(A)
def M(sites,ex,sz=None):           # strong part, weak part; ex = sign of the exchange part on the closing bond
    st=[w for w in range(1<<sites) if sz is None or bin(w).count('1')==sz]; ix={w:i for i,w in enumerate(st)}; P=[np.zeros((len(st),)*2) for _ in (0,1)]
    for a,w in enumerate(st):
        for i in range(sites):
            j=(i+1)%sites
            if (w>>i^w>>j)&1: P[i%2][a,a]+=2; P[i%2][ix[w^(1<<i)^(1<<j)],a]+=2*(ex if i==sites-1 else 1)
    return P
def lsum(H,k,extra):               # upper bound of ln(sum exp(k mu)+extra), eigenvalues with residual bounds
    e,V=np.linalg.eigh(H); n=len(e); nn=np.abs(H).sum(1).max(); R=np.linalg.norm(H@V-V*e)+8*(n+20)*A.EPS*nn*n**.5; G=np.linalg.norm(V.T@V-np.eye(n))+8*(n+20)*A.EPS*n**.5; d=2*(R+2.2*G*nn); m=e.max(); return k*(m+d)+math.log((np.exp(k*(e-m)).sum()+extra*math.exp(-k*m))*(1+1e-11))+1e-10
def half(U1,c,rs,say=True):
    S0,W0=M(6,1); S1,W1=M(6,-1); S,W=M(12,1,6); tau=6*(1+rs[-1]); kap=(1+tau**2/(U1*(U1-tau)))*(1+1e-14); ex=-c*U1*(U1/2-tau); assert ex<-700; ex=1e-290; out=[]
    for r1,r2 in zip(rs,rs[1:]):
        v=np.linalg.eigh(S+((r1**2+r2**2)/2)*W)[1][:,-1]; v=np.abs(v); n=v@v; ms,mw=v@S@v/n*(1-1e-12),v@W@v/n*(1-1e-12); x=y=99.; w=0.
        for r in (r1,r2):
            s2=r*r; mu=ms+s2*mw; e=mu/(1+mu/U1**2)*(1-1e-13); a=lsum(S0+s2*W0,c*kap,ex); a2=lsum(S0+s2*W0,2*c*kap,ex); b1=lsum(S1+s2*W1,c*kap,ex); x=min(x,c*e-2*a-1e-9); y=min(y,2*c*e-2*a2-1e-9); w=max(w,(1+math.exp(b1-a))/2*(1+1e-9))
        try: g=A.rule(x,y,min(w,1.),c,3)
        except ValueError: g=0.
        out.append(g)
        if say: print(f"U >= {U1} c {c} r {r1} {r2}: p(b) {1-math.exp(x):.4f} p(2b) {1-math.exp(y):.4f} W {min(w,1):.6f} floor {g:.4f}/U")
    return out
if __name__=='__main__':
    rs=[0,.06,.12,.16,.195,.2225,.25]+([.28,.31,.3322,.3515625] if len(sys.argv)>3 else []); 
    if sys.argv[1]=='scan':
        for U1 in (160.,240.,320.,480.):
            for c in (1.6,1.8,2.,2.2,2.5): print(U1,c,' '.join('%.3f'%g for g in half(U1,c,rs,False)),flush=True)
    else: o=half(float(sys.argv[1]),float(sys.argv[2]),rs); print('RESULT half-line A floor %.4f/U for U >= %s'%(min(o),sys.argv[1]),'OK' if min(o)>0 else 'FAIL')
