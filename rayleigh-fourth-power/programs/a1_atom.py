# a1: model atom of a2. One-dimensional atom with two electrons (p1^2+p2^2, soft Coulomb), singlet sector: levels T_m = E_m-E_0 and matrix D = x1+x2
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); OUT = sys.argv[1]
from guard import guard, rss; guard()
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def atom(nlev=10,L=24.0,h=0.30,eps=0.15):
    x=np.arange(-L,L+h/2,h); n=len(x)
    # eps: small uniform asymmetry of the potential, so that the atom has a permanent dipole moment (molecule-like)
    d=sp.diags([np.full(n-1,-1/h**2),np.full(n,2/h**2),np.full(n-1,-1/h**2)],[-1,0,1])
    v=-2/np.sqrt(x**2+1)-eps/np.sqrt((x-2)**2+1); I=sp.identity(n)
    X1,X2=np.meshgrid(x,x,indexing='ij')
    H=sp.kron(d+sp.diags(v),I)+sp.kron(I,d+sp.diags(v))+sp.diags((1/np.sqrt((X1-X2)**2+1)).ravel())
    # singlet = symmetric functions: shift antisymmetric ones up
    N=n*n; idx=np.arange(N).reshape(n,n).T.ravel(); S=sp.csr_matrix((np.ones(N),(np.arange(N),idx)),shape=(N,N))
    H=(H+50*(sp.identity(N)-S)/2).tocsc()
    e,u=sl.eigsh(H,k=nlev,sigma=-4.0); o=np.argsort(e); e=e[o];u=u[:,o]
    D=u.T@((X1+X2).ravel()[:,None]*u)
    one=np.linalg.eigvalsh((d+sp.diags(v)).toarray())[0]
    return e-e[0],D,e[0],one-e[0]
if __name__=='__main__':
    T,D,E0,I=atom(); np.savez(os.path.join(OUT,'atom.npz'),T=T,D=D)
    print('E0 %.4f ionisation %.4f'%(E0,I)); print('T',np.round(T,4)); print('D0m',np.round(D[0],4)); print('MB',rss())
