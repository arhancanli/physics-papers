#!/usr/bin/env python3
# Floating point (mpmath 40 digits): trap (a_i,q_i) -> crystal orbit z0(t), Floquet data of the relative motion of two ions, input file for nf.cpp
# units: t in 2/Omega_rf, length: z0 scale so that gamma = Coulomb constant (see NOTES); usage floquet.py ax ay az qx qy qz gamma M out
import sys, mpmath as mp
mp.mp.dps=40
def crystal(az,qz,g,K=16):
    # z''+(az+2 qz cos2t) z = g/z^2, even pi-periodic, Newton on collocation in Fourier space
    if qz==0: return [ (g/az)**(mp.mpf(1)/3) ]+[mp.mpf(0)]*K
    N=K+1; ts=[mp.pi*(j+mp.mpf(1)/2)/(2*N)*1 for j in range(N)]  # half period (0,pi/2) by symmetry
    C=[[mp.cos(2*k*t) for k in range(N)] for t in ts]
    aeff=az+qz**2/2
    z=[mp.mpf(0)]*N; z[0]=(g/aeff)**(mp.mpf(1)/3); z[1]=z[0]*qz/2
    for it in range(60):
        F=mp.matrix(N,1); J=mp.matrix(N,N)
        for i,t in enumerate(ts):
            v=mp.fsum(z[k]*C[i][k] for k in range(N)); w=az+2*qz*mp.cos(2*t)
            F[i]=mp.fsum(-4*k*k*z[k]*C[i][k] for k in range(N))+w*v-g/v**2
            for k in range(N): J[i,k]=(-4*k*k+w+2*g/v**3)*C[i][k]
        d=mp.lu_solve(J,F); z=[z[k]-d[k] for k in range(N)]
        if max(abs(x) for x in d)<mp.mpf(10)**-34: break
    return z
def cosfft(f,K):  # Fourier coefficients f_m of even pi-periodic f = sum f_m e^{2imt}
    N=4*K
    vals=[f(mp.pi*j/N) for j in range(N)]
    return [mp.fsum(vals[j]*mp.cos(2*mp.pi*m*j/N) for j in range(N))/N for m in range(K+1)]
def floquet(Q,M,b0):
    # x''+Q(t)x=0, Q=sum Q_|m| e^{2imt}; X=sum c_m e^{i(b+2m)t}; returns b,c normalised with dx^dp=-i d eta^d etabar
    n=2*M+1; q=lambda k: Q[abs(k)] if abs(k)<len(Q) else mp.mpf(0)
    b=mp.mpf(b0)
    def solve(b):
        # c_0=1, solve others, return defect of m=0 row
        idx=[m for m in range(-M,M+1) if m!=0]
        A=mp.matrix(2*M,2*M); r=mp.matrix(2*M,1)
        for i,m in enumerate(idx):
            for j,k in enumerate(idx): A[i,j]=q(m-k)-((b+2*m)**2 if m==k else 0)
            r[i]=-q(m)
        c=mp.lu_solve(A,r); d=q(0)-b*b+mp.fsum(q(-k)*c[j] for j,k in enumerate(idx))
        cc={0:mp.mpf(1)}; cc.update({k:c[j] for j,k in enumerate(idx)})
        return d,cc
    if len(Q)<2 or all(v==0 for v in Q[1:]): return b,{m:(1/mp.sqrt(2*b) if m==0 else mp.mpf(0)) for m in range(-M,M+1)}
    x0,x1=b,b*mp.mpf('1.01'); f0,f1=solve(x0)[0],solve(x1)[0]
    for _ in range(60):
        if abs(f1-f0)==0 or abs(x1-x0)<mp.mpf(10)**-36: break
        x2=x1-f1*(x1-x0)/(f1-f0); x0,f0=x1,f1; x1=x2; f1=solve(x1)[0]
    b=x1; c=solve(b)[1]
    # 2S=1: S=sum (b+2m) c_m^2 (time mean of Wronskian (X Xbar' - Xbar X')=-2i S)
    S=mp.fsum((b+2*m)*c[m]**2 for m in c)
    s=1/mp.sqrt(2*S); return b,{m:c[m]*s for m in c}
if __name__=="__main__":
    ax,ay,az,qx,qy,qz,g=[mp.mpf(x) for x in sys.argv[1:8]]; M=int(sys.argv[8]); out=sys.argv[9]
    z=crystal(az,qz,g,M+4); L=2*M
    zf=lambda t: mp.fsum(z[k]*mp.cos(2*k*t) for k in range(len(z)))
    i3=cosfft(lambda t: g/zf(t)**3, L) if qz!=0 else [g/z[0]**3]
    def Q(a,q,s):
        r=[s*v for v in i3]+[mp.mpf(0)]*2; r[0]+=a; r[1]+=q; return r
    res=[]
    for (a,q,s) in ((ax,qx,-1),(ay,qy,-1),(az,qz,2)):
        Qq=Q(a,q,s); b0=mp.sqrt(Qq[0]+Qq[1]**2/2); res.append(floquet(Qq,M,b0))
    with open(out,"w") as f:
        print(M,file=f)
        for b,c in res: print(mp.nstr(b,25),*[mp.nstr(c[m],25) for m in range(-M,M+1)],file=f)
        for n in range(3,41):   # g/z0^(n+1) Fourier coefficients m=0..2M
            h=cosfft(lambda t: g/zf(t)**(n+1), L) if qz!=0 else [g/z[0]**(n+1)]+[mp.mpf(0)]*L
            print(n,*[mp.nstr(h[m],25) for m in range(L+1)],file=f)
    print("beta",[mp.nstr(r[0],12) for r in res],"z0 mean",mp.nstr(z[0],10),"z1",mp.nstr(z[1],6))
