"""ctl_half30.py FULL14.npz : tests of half30.py on window S with 14 legs (file of symfile.py), about 1 minute, 250 MB.
 A  the bound for the rounding errors: everything is computed in single precision (u = 2^-24) and in double precision for the same (rounded) candidate; the difference of the two matrices R must stay below the bound E of the single run, row sum by row sum.
 B  the matrix R of half30 against the matrix of the same formula made in another way (all rows as full matrices of 3^7 labels, one sector after the other, no pieces, no tables).
 C  damaged candidates that satisfy (1) and (2) but not (3) must be refused: the rows enlarged by the smallest factor that makes the smallest eigenvalue of (3) negative (found here), and by 1.05; a factor just below must still pass.
 D  a block Z_1 that is not positive must be refused by (2)."""
import sys,os,runpy; H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); os.environ.setdefault('Q','64'); import numpy as np, two30 as T, half30 as h; from two30 import *
got=[]; real=h.half; h.half=lambda *a:(got.append(a),(True,0.,0.))[1]; f=sys.argv[1]; sys.argv=['two30s.py',f]; so=sys.stdout; sys.stdout=open(os.devnull,'w'); runpy.run_path(H+'/two30s.py',run_name='__main__'); sys.stdout=so; C,side,nm,r,g,words,hc=got[0]; n=hc.n; want=list(range(n+1)); good=True
class Dict(dict): files=property(lambda s:list(s))
def cand(sc=1.,ty=np.float64,z=None):
    d=Dict({'V'+side+nm:np.asarray(C['V'+side+nm],ty)*ty(sc),'l'+side+nm:np.asarray(C['l'+side+nm],ty)}); 
    for m in range(-n,n+1): d['Z%s%s_%d'%(side,nm,m)]=np.asarray(C['Z%s%s_%d'%(side,nm,m)],ty)
    return d
sym=lambda R:np.tril(R.astype(float))+np.tril(R.astype(float),-1).T
def run(d): so=sys.stdout; sys.stdout=open(os.devnull,'w'); M=h.matrices(d,side,nm,r,g,words,hc,want); sys.stdout=so; return M
d32=cand(ty=np.float32); d64=Dict({k:v.astype(float) for k,v in d32.items()}); R64=run(d64); h.FL,h.U=np.float32,2.**-24; R32=run(d32); h.FL,h.U=np.float64,2.**-53
for m in want:
    d=np.abs(sym(R32[m][0])-sym(R64[m][0])).sum(1); e=R32[m][1].astype(float); q=float((d/e).max()); good&=q<1; print('A sector',m,'single against double: largest difference in a row %.3g, bound there %.3g, largest quotient %.3g'%(d.max(),e[d.argmax()],q),'ok' if q<1 else 'BAD')
R=run(cand()); B=h.Blocks(n)
full=lambda x:hc.contract(bondtensor(x,words,r,side),r); lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n),dtype=np.int8).T
def plain(F,a,b):                          # entries one leg after the other, as in two30.py
    ix=np.zeros((len(a),len(b)),np.int64); bad=np.zeros(ix.shape,bool)
    for q in range(n): c=CODE[lab[a][:,q][:,None],lab[b][:,q][None,:]]; bad|=c<0; ix=ix*6+np.maximum(c,0)
    X=F[ix]; X[bad]=0; return X
FS=full(C['l'+side+nm]); FG=full([float(w=='N'*g) for w in words]); X={}
for m in want: a=B.sec[m]; S=plain(FS,a,a); x=(S+S.T)/2@C['Z%s%s_%d'%(side,nm,m)]@plain(FG,a,a); X[m]=x+x.T
for v in C['V'+side+nm]:
    F=full(v)
    for m in want:
        for mm in range(max(-n,m-g),min(n,m+g)+1):
            for Y in (plain(F,B.sec[m],B.sec[mm]),plain(F,B.sec[mm],B.sec[m]).T):
                if Y.any(): X[m]-=.5*Y@C['Z%s%s_%d'%(side,nm,mm)]@Y.T
for m in want: d=np.abs(X[m]-sym(R[m][0])).sum(1); q=float((d/R[m][1]).max()); good&=q<1; print('B sector',m,'other way of the same formula: largest difference in a row %.2g, bound %.2g'%(d.max(),R[m][1].max()),'ok' if q<1 else 'BAD')
low=lambda s:min(np.linalg.eigvalsh(sym(x[0]))[0] for x in run(cand(s)).values()); a,b=1.,1.05
if low(b)<0:
    for _ in range(14): c=(a+b)/2; a,b=(c,b) if low(c)>0 else (a,c)
T.SECT=set(want); h.say=lambda *a:None
for s,must in ((1.,True),(a-2e-5,True),(b+2e-5,False),(1.05,False)): o,w,sh=real(cand(s),side,nm,r,g,words,hc); good&=o==must; print('C rows times %.6f:'%s,'PROVED' if o else 'refused','(expected: %s) smallest eigenvalue %.3g'%('PROVED' if must else 'refused',w),'ok' if o==must else 'BAD')
d=cand(); z=d['Z%s%s_1'%(side,nm)].copy(); w,W=np.linalg.eigh(z); z-=1.01*w[0]*np.outer(W[:,0],W[:,0]); d['Z%s%s_1'%(side,nm)]=(z+z.T)/2; o,w,sh=real(d,side,nm,r,g,words,hc); good&=not o; print('D Z_1 with one negative eigenvalue:','PROVED BAD' if o else 'refused ok')
print('RESULT ctl_half30 sign',nm,'legs',2*n,'PASS' if good else 'FAIL','| %.0f MB'%rss())
