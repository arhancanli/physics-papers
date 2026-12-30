# test of Theorem 1.3 (c), (d) for conserved fluxes and bilinear perturbations (floating point; written separately from lattice.py). usage: python3 stability_test.py DISTANCE STEPS SEED LAMBDA...
# H=(i/4) sum A_jk w_j w_k, w=(c_r,d_r), random flux-conserving bilinear V.
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","VECLIB_MAXIMUM_THREADS"): os.environ[k]="2"
import numpy as np, scipy.linalg as sl, sys, time
class Lat:
    def __init__(s,Lx,Ly,seed):
        s.Lx,s.Ly=Lx,Ly; r=np.random.default_rng(seed); N=Lx*Ly; s.N=N
        s.on=r.uniform(-1,1,N); s.vx=r.uniform(-1,1,(N,2,2)); s.vy=r.uniform(-1,1,(N,2,2))
        s.sx=np.ones(N); s.sy=np.ones(N)
    def i(s,x,y): return (x%s.Lx)+s.Lx*(y%s.Ly)
    def A(s,lam):
        N=s.N; A=np.zeros((2*N,2*N)); r=np.arange(N); x=r%s.Lx; y=r//s.Lx
        A[2*r,2*r+1]+=1+lam*s.on
        for sg,v,T0,q in ((s.sx,s.vx,np.array([[-.5,.5],[-.5,.5]]),(x+1)%s.Lx+s.Lx*y),(s.sy,s.vy,np.array([[0,1.],[0,0]]),x+s.Lx*((y+1)%s.Ly))):
            for a in (0,1):
                for b in (0,1): np.add.at(A,(2*q+a,2*r+b),sg*(T0[a,b]+lam*v[:,a,b]))
        return A-A.T
    def flux(s):
        out=[]
        for y in range(s.Ly):
            for x in range(s.Lx):
                if s.sx[s.i(x,y)]*s.sx[s.i(x,y+1)]*s.sy[s.i(x,y)]*s.sy[s.i(x+1,y)]<0: out.append((x,y))
        return out
    def bond(s,p,q): # bond crossed from plaquette p to q
        dx=(q[0]-p[0]+1)%s.Lx-1; dy=(q[1]-p[1]+1)%s.Ly-1
        if dx==1: return s.sy,s.i(p[0]+1,p[1])
        if dx==-1: return s.sy,s.i(p[0],p[1])
        if dy==1: return s.sx,s.i(p[0],p[1]+1)
        return s.sx,s.i(p[0],p[1])
def line(p,q):
    out=[]; p=list(p)
    while tuple(p)!=tuple(q):
        o=tuple(p)
        if p[0]!=q[0]: p[0]+=np.sign(q[0]-p[0])
        else: p[1]+=np.sign(q[1]-p[1])
        out.append((o,tuple(p)))
    return out
def exch(a,e): # exchange fluxes at a and a+(e,0)
    x,y=a
    return line((x,y),(x,y+e))+line((x,y+e),(x+e,y+e))+line((x+e,y),(x,y))+line((x+e,y+e),(x+e,y))
def p0(A,m):
    w,v=sl.eigh(A.T@A,subset_by_index=[0,m]); return v[:,:m],np.sqrt(abs(w[m-1])),np.sqrt(abs(w[m]))
def pol(M): u,_,v=np.linalg.svd(M,full_matrices=False); return u@v
def setflux(L,pairs):
    for p,q in pairs:
        for a,b in line(p,q): arr,k=L.bond(a,b); arr[k]*=-1
def gauge(L,s0,s1):
    # g with s1=g g' s0
    g=np.zeros(L.N); g[0]=1; st=[0]
    while st:
        r=st.pop(); x,y=r%L.Lx,r//L.Lx
        for q,val in ((L.i(x+1,y),s0[0][r]*s1[0][r]),(L.i(x-1,y),s0[0][L.i(x-1,y)]*s1[0][L.i(x-1,y)]),(L.i(x,y+1),s0[1][r]*s1[1][r]),(L.i(x,y-1),s0[1][L.i(x,y-1)]*s1[1][L.i(x,y-1)])):
            if g[q]==0: g[q]=g[r]*val; st.append(q)
    r=np.arange(L.N); x=r%L.Lx; y=r//L.Lx
    ok=np.all(g*g[(x+1)%L.Lx+L.Lx*y]*s0[0]==s1[0]) and np.all(g*g[x+L.Lx*((y+1)%L.Ly)]*s0[1]==s1[1]); assert ok
    if (g<0).sum()>L.N/2: g=-g
    return np.repeat(g,2),int((g<0).sum())
def transport(L,lam,B,hops,ns):
    s0=(L.sx.copy(),L.sy.copy()); m=B.shape[1]; gmin=9; lmax=0
    for a,b in hops:
        arr,k=L.bond(a,b); v0=arr[k]
        for t in range(1,ns+1):
            arr[k]=v0*np.cos(np.pi*t/ns) if t<ns else -v0
            F,l,g=p0(L.A(lam),m); gmin=min(gmin,g); lmax=max(lmax,l); B=pol(F@(F.T@B))
    g,S=gauge(L,s0,(L.sx,L.sy)); L.sx[:],L.sy[:]=s0
    return g[:,None]*B,gmin,lmax,S
if __name__=="__main__":
    e,ns,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); lams=[float(z) for z in sys.argv[4:]]
    L=Lat(4*e,2*e,seed); P=[(0,0),(e,0),(2*e,0),(3*e,0)]; setflux(L,[(P[0],P[1]),(P[2],P[3])]); assert L.flux()==P,L.flux()
    B,l,g=p0(L.A(0),4); x=np.repeat(np.arange(L.N)%L.Lx,2); lab=((x+e//2-0)%L.Lx)//e; _,q=np.linalg.eigh(B.T@(lab[:,None]*B)); B=B@q; Y0=None; h1=exch(P[0],e); h2=exch(P[1],e); t0=time.time()
    prev=0
    for lam in [0.]+lams:
        for z in np.linspace(prev,lam,11)[1:] if lam>prev else []:
            F,l,g=p0(L.A(z),4); B=pol(F@(F.T@B))
        prev=lam
        r=[]; 
        for h in (h1,h2):
            Z,gm,lm,S=transport(L,lam,B,h,ns); r.append((B.T@Z,gm,lm,S))
        R1,R2=r[0][0],r[1][0]
        if Y0 is None: Y0=(R1,R2); print("e",e,"hops",len(h1),"R1(0)=\n",np.round(R1,4))
        sp=lambda R: np.linalg.norm(R-np.round(R),2)
        print("lam %.2f gap_min %.3f level_max %.1e |Y-Y0| %.2e %.2e dist to signed perm %.2e %.2e det %.6f |R1R2-R2R1| %.4f S %d  %.0fs"%(lam,min(r[0][1],r[1][1]),max(r[0][2],r[1][2]),np.linalg.norm(R1-Y0[0],2),np.linalg.norm(R2-Y0[1],2),sp(R1),sp(R2),np.linalg.det(R1),np.linalg.norm(R1@R2-R2@R1,2),r[0][3],time.time()-t0),flush=True)
    print("RESULT stability_test: finished")
