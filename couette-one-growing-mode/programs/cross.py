# both programs build the block matrix of the linearisation in their own orthonormal basis of the same space: the singular values must agree
import sys,json,os;H=os.path.dirname(os.path.abspath(__file__));sys.path[:0]=[H+'/one',H+'/two'];import numpy as np,scipy.linalg as sl;import prog1,prog2
cfg=json.load(open(sys.argv[1]));Lam=float(sys.argv[2]) if len(sys.argv)>2 else 200.;Re,C=prog1.loadsol(cfg['sol']);A=prog1.Op(prog1.trunc(C,*cfg['cut'])[0],Re,Lam,8);L,D,_,_=A.inblock();s1=sl.svdvals(L+np.eye(A.n));d1=sl.eigvalsh(.5*(D+D.T))
Re2,F=prog2.read(cfg['sol']);B=prog2.Form(prog2.cutfield(F,*cfg['cut'])[0],Re2,Lam,8);n=B.n;L=np.zeros((n,n));D=np.zeros((n,n))
for k,(js,W) in B.C.items(): L[:,B.ix[k]],D[:,B.ix[k]]=B.block(k,js,W,False)
s2=sl.svdvals(L+np.eye(n));d2=sl.eigvalsh(.5*(D+D.T));ok=n==A.n and abs(s1-s2).max()<1e-7 and abs(d1-d2).max()<1e-7;print('RESULT cross %s: block %d %d, singular values differ by %.1e, eigenvalues of the symmetric part by %.1e, smallest singular value %.6f'%('OK' if ok else 'FAIL',A.n,n,abs(s1-s2).max(),abs(d1-d2).max(),s1[-1]))
