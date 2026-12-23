# Second set: the pentagon block, own program (1024 states): kernel, particle-hole image under x -> 2x, J_0, Dl, j, nu; exact limit t/U -> 0; and the threshold in U/t.
import numpy as np, resource
def ops(n):
    Z=np.diag([1.,-1]); a=np.array([[0,1.],[0,0]]); out=[]
    for j in range(n):
        m=np.eye(1)
        for i in range(n): m=np.kron(m,Z if i<j else a if i==j else np.eye(2))
        out.append(m)
    return out
c=ops(10); C=[[c[2*i+s] for s in (0,1)] for i in range(5)]; I=np.eye(1024)
sg=np.array([[0,1,-1,-1,1],[1,0,1,-1,-1],[-1,1,0,1,-1],[-1,-1,1,0,1],[1,-1,-1,1,0]],float)
kin=sum(-sg[i,j]*(C[i][s].T@C[j][s]) for s in (0,1) for i in range(5) for j in range(5) if i!=j)
n=[[C[i][s].T@C[i][s] for s in (0,1)] for i in range(5)]; Nd=sum(np.diag(n[i][s]) for i in range(5) for s in (0,1))
att=-sum((n[i][0]-.5*I)@(n[i][1]-.5*I) for i in range(5)); a=[sum(C[i][s] for i in range(5)) for s in (0,1)]
perm=[(2*x)%5 for x in range(5)]; print("x->2x reverses all ten signs:",np.allclose(sg[np.ix_(perm,perm)],-sg),"; fixes a_s (sum over all orbitals)")
def spec(M):   # spectrum with definite particle number
    E=np.zeros(1024); V=np.zeros((1024,1024))
    for N in range(11):
        k=np.where(Nd==N)[0]; w,v=np.linalg.eigh(M[np.ix_(k,k)]); E[k]=w; V[np.ix_(k,k)]=v
    return E,V
def data(U,t=1.):
    E,V=spec(t*kin+U*att); E=E-E.min(); ker=np.where(E<1e-8)[0]; gap=np.sort(E)[len(ker)]; num=sorted(Nd[[np.argmax(abs(V[:,k])) for k in ker]])
    fm,fp=[V[:,[k for k in ker if abs(V[:,k]@(Nd*V[:,k])-m)<1e-6][0]] for m in (4,6)]
    # J_0 = 2 sum int rho^2, rho_{ss'}(s) = <f_-|a_s e^{-sk} a_s'|f_+>; zeta from <f_pm|a*_s e^{-sk} a_s|f_pm> = m +- zeta, and a_s .. a*_s
    J0=0
    for s in (0,1):
        l=V.T@(a[s].T@fm); r=V.T@(a[1-s]@fp); w=l*r; k=abs(w)>1e-14; J0+=2*np.sum(np.outer(w[k],w[k])/(E[k][:,None]+E[k][None,:]))
    zz=0
    for s in (0,1):
        for op in (a[s],a[s].T):
            z=.5*((V.T@(op@fp))**2-(V.T@(op@fm))**2); k=abs(z)>1e-14; zz+=np.sum(np.outer(z[k],z[k])/(E[k][:,None]+E[k][None,:]))
    Dl=4*zz/J0; return len(ker),num,gap,J0,Dl
jD=lambda d:max(d+(d*d*(2*m+1)**2+12-m*(m+1))**.5 for m in range(3)); be=.252731009858663
for U in (200,100,40,20,15,13,12,10):
    k,num,gap,J0,Dl=data(U); print(f"U/t={U}: kernel {k} with N={num}, gap/t={gap:.4f} (8t/U={8/U:.4f}), J0*U={J0*U:.4f}, Dl={Dl:.5f}, j={jD(Dl):.4f}, nu={(be*jD(Dl))**.5:.4f}",flush=True)
lo,hi=10.,20.
for _ in range(12):
    m=(lo+hi)/2
    if be*jD(data(m)[4])<1: hi=m
    else: lo=m
print(f"nu<1 for U/t above {hi:.2f}")
print("RESULT done MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
