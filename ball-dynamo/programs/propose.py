"""Solves the Lyapunov equation A^H H + H A = -R in floating point. Proposes the matrices H; no proof depends on it."""
import numpy as np
from scipy.linalg import schur, get_lapack_funcs
def _rec(A,B,C):   # A^H X + X B = C, A,B upper triangular complex
    n,m=C.shape
    if n<=48 and m<=48:
        tr,=get_lapack_funcs(('trsyl',),(A,B,C)); x,s,i=tr(A,B,C,trana='C'); return x*(1.0/s if s!=1 else 1.0)
    if n>=m:
        h=n//2; X1=_rec(A[:h,:h],B,C[:h]); X2=_rec(A[h:,h:],B,C[h:]-A[:h,h:].conj().T@X1); return np.vstack([X1,X2])
    h=m//2; X1=_rec(A,B[:h,:h],C[:,:h]); X2=_rec(A,B[h:,h:],C[:,h:]-X1@B[:h,h:]); return np.hstack([X1,X2])
def lyap(A,R):     # A^H H + H A = -R
    T,Z=schur(A.astype(complex),output='complex'); C=-(Z.conj().T@R@Z); X=_rec(T,T,C); H=Z@X@Z.conj().T
    H=(H+H.conj().T)/2; return H.real.copy() if np.isrealobj(A) and np.isrealobj(R) else H
