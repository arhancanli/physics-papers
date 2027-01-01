# Common part: free-fermion matrices of the doubled flux model (two orientations on a square lattice), written from the definition
# H = (i/2) sum_r ( m c_r d_r + J u_x [f_{r+x} e_r or f_r e_{r+x}] + J u_y c_{r+y} d_r ),  e=(d-c)/sqrt2, f=(c+d)/sqrt2.
# First form of the x-bond: orientation +1 at r; second form: orientation -1. H = (i/4) sum A_jk g_j g_k, A real antisymmetric.
import numpy as np, resource, sys
S2=np.sqrt(.5)
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1<<20 if sys.platform=='darwin' else 1<<10)
    if m>280: print('memory limit reached, stop'); sys.exit(3)
    return m
class Lat:
    def __init__(s,Lx,Ly):
        s.Lx,s.Ly,s.N=Lx,Ly,Lx*Ly
        s.X,s.Y=np.meshgrid(np.arange(Lx),np.arange(Ly),indexing='ij'); s.r=s.X*Ly+s.Y
        s.rx=np.roll(s.r,-1,0); s.ry=np.roll(s.r,-1,1)          # r+x, r+y
    def A(s,ux,uy,o,m=1.,ext=None):
        """ux,uy: strengths times signs; o: orientation +-1 at each site; ext=(eps,beta,site,kind): two link modes b,b' with A_bb'=eps, A_b,eta=beta"""
        n=2*s.N+(2 if ext else 0); M=np.zeros((n,n)); c=2*s.r.ravel(); d=c+1; cx=2*s.rx.ravel(); cy=2*s.ry.ravel()
        x=ux.ravel(); y=uy.ravel(); p=(o.ravel()>0)
        np.add.at(M,(c,d),m*np.ones(s.N)); np.add.at(M,(cy,d),y)
        # f_{r+x} e_r = (c'+d')(d-c)/2 ; f_r e_{r+x} = (c+d)(d'-c')/2 with ' at r+x
        for (i,j,z) in ((cx,d,.5),(cx,c,-.5),(cx+1,d,.5),(cx+1,c,-.5)): np.add.at(M,(i[p],j[p]),z*x[p])
        q=~p
        for (i,j,z) in ((c,cx+1,.5),(c,cx,-.5),(d,cx+1,.5),(d,cx,-.5)): np.add.at(M,(i[q],j[q]),z*x[q])
        if ext:
            eps,beta,site,kind=ext; b=2*s.N
            M[b,b+1]+=eps; i=2*site
            # factor of the bond term at the site is i b eta, eta = e or f at the left end, f or e (sign) at the right end, d below, c above
            v={'e':(-S2,S2),'f':(S2,S2),'-e':(S2,-S2),'d':(0,1.),'c':(1.,0)}[kind]
            M[b,i]+=beta*v[0]; M[b,i+1]+=beta*v[1]
        return M-M.T
    def string(s,uy,x1,x2,py):
        for x in range(x1+1,x2+1): uy[x%s.Lx,py%s.Ly]*=-1
    def W(s,ux,uy): return np.sign(ux*np.roll(ux,-1,1)*uy*np.roll(uy,-1,0))
def energy(A): return -.25*np.linalg.svd(A,compute_uv=False).sum()
def pfsign(A):
    A=A.copy(); n=len(A); sg=1.
    for k in range(0,n-1,2):
        j=k+1+int(np.argmax(abs(A[k,k+1:])))
        if abs(A[k,j])<1e-14: return 0.
        if j!=k+1: A[[k+1,j]]=A[[j,k+1]]; A[:,[k+1,j]]=A[:,[j,k+1]]; sg=-sg
        a=A[k,k+1]; sg*=np.sign(a); u=A[k,k+2:]/a; v=A[k+1,k+2:].copy()
        A[k+2:,k+2:]+=np.outer(v,u)-np.outer(u,v)
    return sg
bad=0
def check(name,ok,info=''):
    global bad
    if not ok: bad+=1
    print(('ok    ' if ok else 'WRONG ')+name+('  '+info if info else ''),flush=True)
def done():
    print('peak memory %.0f MB'%peak()); print('ALL PASSED' if bad==0 else 'SOME FAILED'); sys.exit(1 if bad else 0)
