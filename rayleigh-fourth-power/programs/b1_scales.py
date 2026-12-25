# b1 (written separately from a1 to a3): the response bound over 16 scales, with at most 2 photons (3 photons on 9 scales); 4-level atom with a permanent
# dipole, an electric vertex and a second vertex that is odd under time reversal.
# Negative control: with the coupling k^{-1/2} instead of k^{1/2} the change from one scale to the next must not shrink with the scale.
# P2: constant and sign of the kernel from the exactly solvable oscillator; integral over the sphere; value of kappa(0).
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); OUT = sys.argv[1]
from guard import guard, rss; guard()
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools
mb = lambda: rss(550)
T=np.diag([0,.6,1.1,1.7]).astype(complex)
D=np.array([[.4,.9,.2,.1],[.9,-.3,.7,.3],[.2,.7,.1,.8],[.1,.3,.8,-.5]],complex)
Lm=np.array([[0,.5j,-.3j,.2j],[-.5j,0,.6j,.1j],[.3j,-.6j,0,.4j],[-.2j,-.1j,-.4j,0]]); al=.3
def run(g,nm,nph,mode='ok'):
    ks=2.0**(-np.arange(nm)-1.0)
    occ=[o for n in range(nph+1) for o in itertools.combinations_with_replacement(range(nm),n)]; ix={o:i for i,o in enumerate(occ)}
    out=[]; dm=D[0,0].real
    for M in range(3,nm+1):                       # modes 0..M-1 present, s = ks[M-1]
        sub=[o for o in occ if all(m<M for m in o)]; jx={o:i for i,o in enumerate(sub)}; nf=len(sub)
        r,c,v=[],[],[]
        for o in sub:
            if len(o)<nph:
                for m in range(M):
                    p=tuple(sorted(o+(m,))); cpl=ks[m]**2 if mode!='ir' else ks[m]     # shell norm of k^{1/2} resp. k^{-1/2}
                    r.append(jx[p]); c.append(jx[o]); v.append(.35*cpl*np.sqrt(p.count(m)))
        C=sp.csr_matrix((v,(r,c)),(nf,nf)); Hf=sp.diags([sum(ks[m] for m in o) for o in sub]); I=sp.identity(nf); I4=sp.identity(4)
        Lx=Lm+(.4*np.eye(4) if mode=='mean' else 0)
        E0=None
        for _ in range(4):
            B=D-dm*np.eye(4); gam=np.sum((.35*ks[:M]**2)**2/ks[:M]) if mode!='ir' else 0
            H=sp.kron(T,I)+sp.kron(I4,Hf)+g*sp.kron(B,-1j*C+1j*C.T)+g*al*sp.kron(Lx,C+C.T)+g*g*gam*sp.kron(B@B,I); H=H.tocsc()
            x0=np.zeros(4*nf,complex); x0[0]=1; e0=0.
            lu=sl.splu((H+.05*sp.identity(4*nf)).tocsc()) if _==0 else lu
            x=x0
            for it in range(6):                    # inverse iteration with Rayleigh shift slightly below
                e=np.vdot(x,H@x).real; rs=np.linalg.norm(H@x-e*x)
                if rs<1e-13: break
                x=sl.splu((H-(e-.02*ks[M-1])*sp.identity(4*nf)).tocsc()).solve(x); x/=np.linalg.norm(x)
            e=np.vdot(x,H@x).real
            nd=np.vdot(x,sp.kron(D,I)@x).real
            if abs(nd-dm)<1e-12: break
            dm=nd
        s=ks[M-1]; B=D-dm*np.eye(4); P=lambda u:u-x*np.vdot(x,u)
        w=sl.eigsh(H,k=2,sigma=e-.02*s,which='LM',return_eigenvectors=False); gap=np.sort(w)[1]-np.sort(w)[0]
        q=[]; me=[]
        for L in (B,Lx):
            for z in (0,s/4,-s/4):
                b=P(sp.kron(L,I)@x); y=P(sl.splu((H-(e+z+1e-13)*sp.identity(4*nf)).tocsc()).solve(b)) if z else P(sl.splu((H-(e-1e-7*s)*sp.identity(4*nf)).tocsc()).solve(b))
                q.append(np.linalg.norm(y)); 
                if L is B and z: me.append(np.vdot(b,y).real)
        out.append((s,gap/s,max(q[:3]),max(q[3:]),sum(me),abs(np.vdot(x,sp.kron(Lx,I)@x)),q[0],q[3],g))
    return out
def show(t,o):
    print(t); prev=None
    for i,(s,gp,q,qm,m,l,q0,qm0,g) in enumerate(o):
        if i in (0,1,3,6,9,12,len(o)-1): print('  s=%.2e gap/s %.3f  q_el %.5f q_mag %.5f  m(s/4) %.6f  |<Lm>| %.1e  step at zeta=0: d_el/(g^2 s) %s d_mag/(g^2 s) %s'%(s,gp,q,qm,m,l,*(('-','-') if i==0 else ('%.4f'%(abs(q0-o[i-1][6])/s/g**2),'%.4f'%(abs(qm0-o[i-1][7])/s/g**2)))))
for g in (.1,.4): show('P1 g=%.1f, <=2 photons'%g,run(g,16,2)); print('  MB %.0f'%mb(),flush=True)
show('P1 g=0.4, <=3 photons',run(.4,9,3)); print('  MB %.0f'%mb(),flush=True)
show('CONTROL (i) g=0.4, coupling k^{-1/2}',run(.4,14,2,'ir'))
b=D-D[0,0]*np.eye(4); f=b[0,1:].real; t=np.diag(T)[1:].real; print('free: q %.5f  m(0) %.6f'%(np.sqrt(np.sum((f/t)**2)),2*np.sum(f*f/t)))
# P2 oscillator p^2+W^2x^2/4, coupling (p+gA(0))^2: exact kernel 2 pi i d(w-w') g^2 (w/2) kappa^2 M_d, M_d = 2/(W^2-w^2-2g^2w^2 S(w)); beam average
from numpy.polynomial.legendre import leggauss
W=1.;kap=lambda k:np.exp(-k*k/2)/(np.sqrt(2)*np.pi)
def S(w,n=4000):
    x,h=leggauss(n); k=(x+1)*5; h=h*5; f=lambda k:4*np.pi*k*k*kap(k)**2*2/3
    pv=np.sum(h*(f(k)-f(w))/(k*k-w*w))+f(w)*np.log((10-w)/(10+w))/(2*w); return pv+1j*np.pi*f(w)/(2*w)
for w in (.3,.03,.003): print('P2 oscillator g=0.3 w=%.3f  |M_dressed/M_free(0)-1| = %.2e, unitarity defect %.1e'%(w,abs(W**2/(W**2-w*w-2*.09*w*w*S(w))-1),
    abs(abs(1+2j*np.pi*.09*(w/2)*kap(w)**2*2/(W**2-w*w-2*.09*w*w*S(w))*(8*np.pi/3)*w*w)-1)))
u,hu=leggauss(200); print('P2 int|P(k)e|^2 = %.10f, 8pi/3 = %.10f; (2pi)^4 kappa(0)^4/4 = %.10f'%(2*np.pi*np.sum(hu*(1-u*u)),8*np.pi/3,(2*np.pi)**4*kap(0)**4/4))
print('RESULT done, MB %.0f'%mb())
