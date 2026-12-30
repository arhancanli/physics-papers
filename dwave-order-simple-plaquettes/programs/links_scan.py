"""All 65535 ways to join two squares by bonds of one strength (floating point, site basis, all levels of one square; separate code):
smallest and largest D among the links with X != 0, and the cost of the virtual states (Section 3.2).   usage: links_scan.py U1 U2 ...  |  links_scan.py range U1 U2 N"""
import sys
import numpy as np
def ann(p):                      # annihilator of mode p on 8 modes, mode = 2*site+spin
    M=np.zeros((256,256))
    for s in range(256):
        if s>>p&1: M[s^(1<<p),s]=(-1)**bin(s&((1<<p)-1)).count('1')
    return M
C=[ann(p) for p in range(8)]
NUM=np.array([bin(s).count('1') for s in range(256)])
SEC={n:np.where(NUM==n)[0] for n in range(9)}
def cm(i,s,a,b): return C[2*i+s][np.ix_(SEC[a],SEC[b])]
def hR(U,n):
    H=np.zeros((256,256))
    for i in range(4):
        for s in (0,1):
            K=C[2*i+s].T@C[2*((i+1)%4)+s]; H-=K+K.T
        H+=U*(C[2*i].T@C[2*i]@C[2*i+1].T@C[2*i+1])
    return H[np.ix_(SEC[n],SEC[n])]
def data(U):
    E={};W={}
    for n in range(1,6): E[n],W[n]=np.linalg.eigh(hR(U,n))
    mu=(E[4][0]-E[2][0])/2; e0=E[4][0]-4*mu
    eps={n:E[n]-mu*n-e0 for n in E}
    return E,W,mu,eps
def forms(U):
    E,W,mu,eps=data(U); v4=W[4][:,0]; v2=W[2][:,0]
    a43=np.array([[W[3].T@cm(i,s,3,4)@v4 for s in (0,1)] for i in range(4)])     # <m3|c|4>
    a45=np.array([[W[5].T@cm(i,s,4,5).T@v4 for s in (0,1)] for i in range(4)])   # <m5|c*|4>
    a21=np.array([[W[1].T@cm(i,s,1,2)@v2 for s in (0,1)] for i in range(4)])     # <m1|c|2>
    a23=np.array([[W[3].T@cm(i,s,2,3).T@v2 for s in (0,1)] for i in range(4)])   # <m3|c*|2>
    d33=1/(eps[3][:,None]+eps[3][None]); d35=1/(eps[3][:,None]+eps[5][None]); d13=1/(eps[1][:,None]+eps[3][None]); d15=1/(eps[1][:,None]+eps[5][None])
    def Q(a,b,d):
        L=np.array([[[np.multiply.outer(a[i,s],b[j,s])*d for s in (0,1)] for j in range(4)] for i in range(4)]).sum(2) # state of (ij): sum over s of |m>|n>
        R=np.array([[[np.multiply.outer(a[i,s],b[j,s]) for s in (0,1)] for j in range(4)] for i in range(4)]).sum(2)
        return (L.reshape(16,-1)@R.reshape(16,-1).T)
    def sw(M):  # exchange roles of R and R' : (ij)->(ji)
        return M.reshape(4,4,4,4).transpose(1,0,3,2).reshape(16,16)
    q44=Q(a43,a45,d35); A44=-(q44+sw(q44))
    q22=Q(a21,a23,d13); A22=-(q22+sw(q22))
    A24=-(Q(a43,a23,d33)+sw(Q(a21,a45,d15)))      # R=4,R'=2 : R loses (3), R' gains (3);  R gains (5), R' loses (1)
    # X : R 4->3->2, R' 2->3->4 ; amplitude +sum <2|c_k|m><m|c_i|4><4|d*_l|n><n|d*_j|2>/(..)
    A32=np.array([[W[3].T@cm(i,s,2,3).T@v2 for s in (0,1)] for i in range(4)])   # <m|c*_k|2> = <2|c_k|m>
    A34=np.array([[W[3].T@cm(i,s,3,4)@v4 for s in (0,1)] for i in range(4)])     # <n|d_l|4> = <4|d*_l|n>
    L=np.array([[[np.multiply.outer(a43[i,s],a23[j,s])*d33 for s in (0,1)] for j in range(4)] for i in range(4)]).sum(2).reshape(16,-1)
    R=np.array([[[np.multiply.outer(A32[k,s],A34[l,s]) for s in (0,1)] for l in range(4)] for k in range(4)]).sum(2).reshape(16,-1)
    AX=L@R.T; AX=(AX+AX.T)/2
    return dict(A44=(A44+A44.T)/2,A22=(A22+A22.T)/2,A24=(A24+A24.T)/2,AX=AX,E=E,W=W,mu=mu,eps=eps,g=eps[3][0],v4=v4,v2=v2)
if __name__=='__main__':
    S=((np.arange(65536)[:,None]>>np.arange(16))&1).astype(float); a=sys.argv[1:]; best=(9,0)
    for U in (np.linspace(float(a[1]),float(a[2]),int(a[3])) if a[0]=='range' else map(float,a)):
        f=forms(U); A24=f['A24']; V=f['A44']+f['A22']-A24-A24.reshape(4,4,4,4).transpose(1,0,3,2).reshape(16,16); X=f['AX']      # V = e44+e22-e24-e42
        v=np.einsum('ni,ij,nj->n',S,V,S,optimize=True); x=np.einsum('ni,ij,nj->n',S,X,S,optimize=True); ok=np.abs(x)>1e-6*np.abs(v)+1e-9; D=np.where(ok,v/(2*np.abs(x)+1e-300),9)
        t=np.eye(4).ravel(); Dp=(t@V@t)/(2*abs(t@X@t)); best=min(best,(D.min(),U))
        if a[0]!='range': e=f['eps']; c=min(e[3][0]+e[3][4],e[3][0]+e[5][0],e[1][0]+e[3][0],e[1][0]+e[5][0]); print('U=%.4f links with X != 0: %d of 65535 ; smallest D %.6f, largest %.3f ; four parallel bonds D %.6f ; cheapest virtual state %.4f, next %.4f'%(U,ok.sum(),D.min(),D[ok].max(),Dp,2*e[3][0],c),flush=True)
    print('RESULT SCAN OK smallest D %.6f at U=%.4f'%best)
