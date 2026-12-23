"""Test of the two C kernels of program 1 against Arb (evidence that the compiled code does what the error analysis assumes; not part of the proof).
usage: test_kernels.py OUT.log"""
import sys, os, importlib.util
import numpy as np
from flint import arb_mat, ctx
H=os.path.dirname(os.path.abspath(__file__)); s=importlib.util.spec_from_file_location('p1_float',os.path.join(H,'p1_float.py')); p=importlib.util.module_from_spec(s); s.loader.exec_module(p)
ctx.prec=200; f=open(sys.argv[1],'w'); bad=0; rng=np.random.default_rng(7)
def say(*a): print(*a,file=f,flush=True)
def test(name,v,info=''):
    global bad; bad+=not v; say('ok ' if v else 'BAD',name,info)
am=lambda X: arb_mat(X.shape[0],X.shape[1],X.ravel().tolist()); ab=lambda M: np.array([float(abs(x).upper()) for x in M.entries()]).reshape(M.nrows(),M.ncols())
for n,k,m,sc in ((7,5,9,0),(50,48,49,3),(130,97,101,6),(200,211,190,0)):
    A=rng.standard_normal((n,k))*10.**rng.uniform(-sc,sc,(n,k)); B=rng.standard_normal((k,m))*10.**rng.uniform(-sc,sc,(k,m)); err=ab(am(A)*am(B)-am(p.mul(A,B))); bound=ab(am(abs(A))*am(abs(B)))*p.gam(k)
    test('product %dx%dx%d'%(n,k,m),bool((err<=bound).all()),'largest error / bound %.3f'%float((err/bound).max()))
for n in (5,47,48,49,97,220):
    X=rng.standard_normal((n,n)); S=X@X.T; S=(S+S.T)/2+np.eye(n)*1e-3; L=np.array(S,order='C'); ok=p.KER.chol(n,p.ptr(L))==1; L=np.tril(L); E=ab(am(L)*am(L).transpose()-am(S)); bound=ab(am(abs(L))*am(abs(L)).transpose())*p.gam(n+1)
    test('Cholesky n=%d'%n,ok and bool((E<=bound).all()),'largest error / bound %.3f'%float((E/bound).max()))
    w=np.linalg.eigvalsh(S)[0]; test('  lower bound of the spectrum n=%d'%n,p.exceeds(S,.9*w) and not p.exceeds(S,1.1*w),'smallest eigenvalue %.3e'%w)
    T=S-1.01*w*np.eye(n); test('  indefinite matrix refused n=%d'%n,not p.exceeds(T,0.) and p.KER.chol(n,p.ptr(np.array(T,order='C')))==0)
say('RESULT test_kernels','ALL AS EXPECTED' if not bad else '%d UNEXPECTED'%bad); sys.exit(bad>0)
