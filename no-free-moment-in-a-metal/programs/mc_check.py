"""Monte Carlo in continuous imaginary time for the Kondo impurity in infinite volume, without a logarithmic grid (worldline_mc.c, needs the compiler cc).
Written from the statements of the paper. Part 1: small hosts against exact diagonalisation. Part 2: simple cubic lattice, E_F=1.1, J=4: the local
susceptibility stops growing. Part 3, controls that must grow like 1/T: J=-4 in the same metal, and a density proportional to |E| (graphene-like).
Statistical errors are one standard deviation from 20 blocks. Floating point; no part of the proof."""
import os, resource, subprocess, sys, tempfile
import numpy as np
from scipy.special import j0
HERE=os.path.dirname(os.path.abspath(__file__)); TMP=tempfile.mkdtemp(); BIN=os.path.join(TMP,'mc'); TAB=os.path.join(TMP,'table')
subprocess.run(['cc','-O3','-ffast-math','-o',BIN,os.path.join(HERE,'worldline_mc.c'),'-lm'],check=True)

def g_cubic(EF,w):
    """Green function of one site at i w + E_F: -i int_0^inf exp(i z t) J_0(2t)^3 dt; moments for large w."""
    w=np.asarray(w); z=1j*w+EF; out=np.zeros(len(w),complex); big=w>40
    out[big]=sum(m/z[big]**(2*k+1) for k,m in enumerate((1,6,90,1860)))
    for i in np.where(~big)[0]:
        tm=min(40/w[i],4000.); n=2*int(tm/.04)+200; t=np.linspace(0,tm,n+1); q=np.ones(n+1); q[1:-1:2]=4; q[2:-1:2]=2
        out[i]=-1j*(tm/n/3)*np.sum(q*np.exp((1j*EF-w[i])*t)*j0(2*t)**3)
    return out
def table(g,c,J,beta,M=8000,N=3000):
    """<c(tau)c*> of the orbital with the potential -J/4; c: mean energy of the orbital without it."""
    w=(2*np.arange(N)+1)*np.pi/beta; c-=J/4; r=1/(1/g(w)+J/4)-1/(1j*w-c); tau=np.linspace(0,beta,M+1); x=np.zeros(M+1)
    for a in range(0,N,500): x+=2/beta*np.real(np.exp(-1j*np.outer(tau,w[a:a+500]))@r[a:a+500])
    free=np.exp(-c*tau)/(1+np.exp(-beta*c)) if c>=0 else np.exp(c*(beta-tau))/(1+np.exp(beta*c)); P=free-x
    assert P.min()>0 and abs(P[0]+P[-1]-1)<1e-4
    with open(TAB,'w') as f: f.write('%.15g %.15g %d\n'%(beta,1-P[0],M)+'\n'.join('%.10g'%p for p in P)+'\n')
def mc(g,c,J,beta,n,seed=1):
    table(g,c,J,beta); return [float(x) for x in subprocess.run([BIN,TAB,str(J),str(int(n)),str(seed)],capture_output=True,text=True,check=True).stdout.split()]
def exact(E,wt,J,beta):
    n=len(E); d=2*n; Z=np.diag([1.,-1]); a=np.array([[0,1.],[0,0]]); I=np.eye(2)
    def op(i):
        m=np.eye(1)
        for k in range(d): m=np.kron(m,Z if k<i else a if k==i else I)
        return m
    c=[op(i) for i in range(d)]; cu=sum(np.sqrt(wt[i])*c[i] for i in range(n)); cd=sum(np.sqrt(wt[i])*c[n+i] for i in range(n))
    H0=sum(E[i]*(c[i].T@c[i]+c[n+i].T@c[n+i]) for i in range(n)); Sz=np.diag([.5,-.5]); Sp=a
    e,v=np.linalg.eigh(np.kron(H0,I)+J/2*(np.kron(cu.T@cu-cd.T@cd,Sz)+np.kron(cd.T@cu,Sp)+np.kron(cu.T@cd,Sp.T))); e-=e[0]
    S=v.T@np.kron(np.eye(2**d),Sz)@v; b=np.exp(-beta*e); D=e[:,None]-e[None]; z=abs(D)<1e-9
    k=np.where(z,beta*b[:,None],(b[None]-b[:,None])/np.where(z,1,D))
    return (S**2*k).sum()/b.sum(),beta**2*(S**2*np.exp(-beta/2*(e[:,None]+e[None]))).sum()/b.sum()
ok=[]
for J in (2.,-2.):
    E,wt,beta=[-1.,.1,1.3],[.3,.3,.4],6.; r=mc(lambda w:sum(p/(1j*w-e) for p,e in zip(wt,E)),float(np.dot(E,wt)),J,beta,3e6); x=exact(E,wt,J,beta)
    print('1 small host, J=%+g, T=%.3f: chi_loc %.4f +- %.4f, exact %.4f; beta^2 C(beta/2) %.3f +- %.3f, exact %.3f'%(J,1/beta,r[0],r[1],x[0],r[2],r[3],x[1]),flush=True)
    ok.append(abs(r[0]-x[0])<4*r[1]+.004*x[0] and abs(r[2]-x[1])<4*r[3]+.004*x[1])
def series(name,g,c,J,Ts,steps):
    out=[]
    for T,n in zip(Ts,steps):
        r=mc(g,c,J,1/T,n,3); out.append(r); print('%s T=%.4f: chi_loc %.4f +- %.4f; T chi_loc %.4f; beta^2 C(beta/2) %.3f +- %.3f'%(name,T,r[0],r[1],T*r[0],r[2],r[3]),flush=True)
    return np.array(out)
cub=lambda w:g_cubic(1.1,w); gra=lambda w:-1j*w*np.log1p(1/w**2)
r=series('2 cubic lattice, E_F=1.1, J=4, ',cub,-1.1,4.,(.47,.15,.051),(4e6,4e6,2.8e6)); ok.append(r[2,0]<r[1,0]*1.15)
r=series('3 control, cubic lattice, J=-4,',cub,-1.1,-4.,(.47,.15,.051),(1e6,1e6,1e6)); ok.append(r[2,0]>2.5*r[1,0]>6*r[0,0])
r=series('3 control, density |E|, J=0.4, ',gra,0.,.4,(.13,.016,.0053),(1e6,1e6,1e6)); ok.append(r[2,0]>2.5*r[1,0]>15*r[0,0])
for f in os.listdir(TMP): os.remove(os.path.join(TMP,f))
os.rmdir(TMP); u=max(resource.getrusage(q).ru_maxrss for q in (resource.RUSAGE_SELF,resource.RUSAGE_CHILDREN))/(1e6 if sys.platform=='darwin' else 1e3)
print('ALL PASS' if all(ok) else 'FAIL',[bool(x) for x in ok],'peak %.0f MB'%u); sys.exit(0 if all(ok) else 1)
