"""Figure: first level in the gap (floating point, RK4 for the Riccati equation of m=F/G) and the pole beyond the critical charge
(floating Newton with the transport of program 2). Illustration only; nothing in the proofs uses it.  figure.py OUT.pdf [DATA.txt]"""
import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys,math; sys.path.insert(0,HERE)
import p2_all as q
AL=1/137.035999177; LAM=386.15926744
def rk(f,x0,x1,y,n):
    h=(x1-x0)/n; x=x0
    for _ in range(n):
        a=f(x,y); b=f(x+h/2,y+h/2*a); c=f(x+h/2,y+h/2*b); d=f(x+h,y+h*c); y+=h/6*(a+2*b+2*c+d); x+=h
    return y
def W(E,Z,k):
    z=Z*AL; R=1.2*(2.5*Z)**(1/3)/LAM; lam=math.sqrt(max(1-E*E,1e-12)); rm=min(30/lam,250.0)
    V=lambda r: -z/r if r>=R else -(z/R)*(1.5-0.5*(r/R)**2)
    f=lambda s,m: (lambda r:r*(1-E+V(r))+2*k*m-r*(1+E-V(r))*m*m)(math.exp(s))
    b=1-E-z/rm; a=1+E+z/rm; m0=(k/rm-math.sqrt(k*k/rm/rm+max(a*b,1e-9)))/a
    mo=rk(f,math.log(rm),math.log(R),m0,1500); r0=1e-3*R
    if k==-1: mi=rk(f,math.log(r0),math.log(R*(1-1e-12)),r0*(1-E+V(0))/3,400)
    else:
        g=lambda s,n: (lambda r:r*(1+E-V(r))-2*k*n-r*(1-E+V(r))*n*n)(math.exp(s)); mi=1/rk(g,math.log(r0),math.log(R*(1-1e-12)),r0*(1+E-V(0))/3,400)
    return mo-mi
def level(Z,k,E):
    for _ in range(40):
        w=W(E,Z,k); d=(W(E+1e-6,Z,k)-w)/1e-6; s=max(min(w/d,0.05),-0.05); E=min(max(E-s,-0.99999),0.99)
        if abs(s)<1e-9: break
    return E
S=[]
for k,name,Zc,z0,z1,E in ((-1,'1s',169.70646057,140,181,0.16437),(1,'2p',182.62684647,160,189,0.35)):
    A=[];Z=z0
    while Z<Zc-0.02: E=level(Z,k,E); A.append((Z,E)); Z+=1.0 if Zc-Z>1.5 else 0.5
    A.append((Zc,-1.0)); B=[]; Z=math.ceil(Zc*2)/2+0.5; P=complex(-1-0.0625*(Z-Zc)-0.0011*(Z-Zc)**2,0)
    while Z<=z1+1e-9:
        P=q.root(Z,k,'ball',('A','1.2'),P); B.append((Z,P.real,-P.imag)); P=complex(P.real-0.035,P.imag*1.2); Z+=0.5
    S.append((name,Zc,A,B)); print(name,'levels',[(a,round(b,5)) for a,b in A[::6]],'poles',[(a,round(b,6),'%.4g'%c) for a,b,c in B[::4]],flush=True)
if len(sys.argv)>2:
    with open(sys.argv[2],'w') as f:
        for n,Zc,A,B in S:
            for a,b in A: f.write(f'{n} level {a:.4f} {b:.6f}\n')
            for a,b,c in B: f.write(f'{n} pole {a:.4f} {b:.6f} {c:.6e}\n')
import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
plt.rcParams.update({'font.size':9,'font.family':'serif','mathtext.fontset':'cm','pdf.fonttype':42})
fig,(x,y)=plt.subplots(1,2,figsize=(6.3,2.7))
for (n,Zc,A,B),c,l in zip(S,('#1f4e9c','#b3441e'),(r'$1s_{1/2}$',r'$2p_{1/2}$')):
    x.plot([a for a,b in A],[b for a,b in A],color=c,label=l); x.plot([Zc]+[b[0] for b in B],[-1]+[b[1] for b in B],color=c,ls='--'); x.plot([Zc],[-1],'o',color=c,ms=4)
    y.semilogy([b[0] for b in B],[b[2] for b in B],color=c,ls='--',label=l); y.axvline(Zc,color=c,lw=0.6,ls=':')
x.axhline(-1,color='k',lw=0.6); x.set_xlabel(r'$Z$'); x.set_ylabel(r'$E$ or Re$\,E_*$  $(m_ec^2)$'); x.legend(frameon=False); y.set_xlabel(r'$Z$'); y.set_ylabel(r'$-$Im$\,E_*$  $(m_ec^2)$'); y.set_ylim(1e-13,3e-2); y.legend(frameon=False,loc='lower right')
fig.tight_layout(); fig.savefig(sys.argv[1],metadata={'Creator':None,'Producer':None,'CreationDate':None}); print('RESULT figure written')
