# finite elements on a grid of cells; every cell carries a symmetric sheet conductance (s11, s22, s12); both diagonals averaged
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
LN2PI = np.log(2)/np.pi
TRI = [((0,-1,-1),(1,1,0),(3,0,1)), ((2,1,1),(3,-1,0),(1,0,-1)), ((1,1,-1),(2,0,1),(0,-1,0)), ((3,-1,1),(0,0,-1),(2,1,0))]
def matrix(corner, s11, s22, s12, size):      # corner = 4 arrays of node numbers a(0,0) b(1,0) c(1,1) d(0,1)
    I=[];J=[];V=[]
    for t in TRI:
        for (p,px,py) in t:
            for (q,qx,qy) in t:
                I.append(corner[p]); J.append(corner[q]); V.append(.25*(px*qx*s11+py*qy*s22+(px*qy+py*qx)*s12))
    return sp.csc_matrix((np.concatenate(V),(np.concatenate(I),np.concatenate(J))),shape=(size,size))
def readings(A, c):                           # c = nodes of contacts 1,2,3,4; A = conductance matrix; R1 = V43/I12, R2 = V14/I23
    n=A.shape[0]; lu=sl.splu(A[1:,1:]); v=[]
    for p,q in ((0,1),(1,2)):
        b=np.zeros(n); b[c[p]]+=1; b[c[q]]-=1; v.append(np.concatenate([[0],lu.solve(b[1:])]))
    return v[0][c[3]]-v[0][c[2]], v[1][c[0]]-v[1][c[3]]
def square(s11,s22,s12):
    n=s11.shape[0]; g=np.arange((n+1)**2).reshape(n+1,n+1); f=lambda a:a.ravel()
    return matrix([f(g[:-1,:-1]),f(g[1:,:-1]),f(g[1:,1:]),f(g[:-1,1:])],f(s11),f(s22),f(s12),(n+1)**2), g
def rim(g): return np.concatenate([g[:-1,0],g[-1,:-1],g[:0:-1,-1],g[0,:0:-1]])
def total(R1,R2,r): return sum(np.exp(min(-np.pi*R/r,50)) for R in (R1,R2))
def value(R1,R2):                             # van der Pauw value of two positive readings
    lo,hi=1e-12,1e12
    for _ in range(200):
        m=(lo*hi)**.5; lo,hi=(m,hi) if total(R1,R2,m)<1 else (lo,m)
    return lo
def patches(rng,n,c):
    f=np.zeros((n,n))
    for _ in range(rng.integers(1,9)):
        x,y=rng.integers(0,n,2); w,h=rng.integers(2,n,2); f[x:x+w,y:y+h]+=rng.normal()
    return np.exp(c*f)
