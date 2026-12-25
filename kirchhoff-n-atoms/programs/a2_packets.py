"""Program A2, written separately from A1: no matrix K, no diagonalisation.  The packet operator B_f is propagated back in time by a fourth order splitting scheme on
Gauss-Legendre frequencies; three kinds of atoms, another hole; packets spread over both channels with complex phases.  Compares <B_b^* B_a> with int <f^a,(1-SS^*)f^b> n dnu."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard
import numpy as np
gl,gw = np.polynomial.legendre.leggauss(700); V = 9.0; v = V*(gl+1)/2; dv = V*gw/2; n = len(v)
Om = np.array([0.8,1.5]); H = np.array([[0.5,-0.6],[0.7,0.3]])                       # hole: modes x channels
at = [(0.7,0.4,0.9,(0.9,-0.6)),(1.5,0.6,1.8,(0.5,1.0)),(2.4,0.9,1.5,(1.0,0.3))]       # frequency, width, strength, direction
hole = np.sqrt(np.exp(-v/3.0))                                                        # another cut-off than A1
kq = H[:,:,None]*(hole*np.sqrt(dv))                                                   # 2 x 2 x n
Ys = np.array([np.sqrt(s*(2/np.pi)*g*v**2/((c*c-v*v)**2+g*g*v*v)*dv)/v*np.array(d)[:,None] for c,g,s,d in at])   # species x 2 x n
def Kapply(x,X,q):                                                                    # K (x,X,q)
    w = Om*x + np.einsum('akn,an->k',Ys,v*X); s = v*q + np.einsum('kjn,k->jn',kq,x)
    return Om*w + np.einsum('kjn,jn->k',kq,s), v*np.einsum('akn,k->an',Ys,w) + v*v*X, v*s
def back(al,be,T,dt=0.05):                                                            # d/dt al = -K be, d/dt be = al
    m = int(round(T/dt)); c = 1/(2-2**(1/3)); cs = [c,1-2*c,c]; al=[a.copy() for a in al]; be=[b.copy() for b in be]
    for _ in range(m):
        for g in cs:
            h=g*dt
            for b,a in zip(be,al): b += h/2*a
            for a,k in zip(al,Kapply(*be)): a -= h*k
            for b,a in zip(be,al): b += h/2*a
    return al,be
def packet(F,t0,t):                                                                   # F: channels x n (values f_j(nu)), normalised in L2(dv)
    ph = np.conj(F)*np.exp(1j*v*(t-t0))*np.sqrt(dv)
    z = lambda: [np.zeros(2,complex),np.zeros((3,n),complex),None]
    a,b = z(),z(); a[2] = ph*np.sqrt(v/2); b[2] = ph*1j/np.sqrt(2*v); return back(a,b,t)
def expect(f1,f2,betas,light):                                                        # <B1^* B2> and <B1 B2>
    (a1,b1),(a2,b2) = f1,f2; s1=s2=0
    var = [(light[0]/Om,light[1]*Om),None,(1/(2*v),v/2)]
    for i in (0,1,2):
        if i==1:
            ct = np.array([1/np.tanh(b*v/2) for b in betas]); vx,vp = ct/(2*v),ct*v/2
        else: vx,vp = var[i]
        s1 += np.sum(np.conj(a1[i])*a2[i]*vx+np.conj(b1[i])*b2[i]*vp + .5j*(np.conj(a1[i])*b2[i]-np.conj(b1[i])*a2[i]))
        s2 += np.sum(a1[i]*a2[i]*vx+b1[i]*b2[i]*vp + .5j*(a1[i]*b2[i]-b1[i]*a2[i]))
    return s1,s2
fine = np.linspace(0,60,600001)[1:]; dk = fine[1]-fine[0]; cg = np.exp(-fine/3.0)
def smat(z):                                                                          # S(nu) and absorption A(nu), Gam^ by principal value on a fine grid
    im = (np.pi/2)*np.exp(-z/3.0); reg = (cg-np.exp(-z/3.0))/(fine**2-z*z+1e-300); reg[np.argmin(abs(fine-z))] = 0
    hz = np.sum(reg)*dk + np.exp(-z/3.0)*(-np.log((60+z)/(60-z))/(2*z)); G = im - 1j*z*hz    # Gam^(z) = -i z h(z), h = P + i pi/(2z) kappa^2
    O = np.diag(1/Om); e = np.eye(2)+sum(s*np.outer(d,d)/(c*c-z*z-1j*g*z) for c,g,s,d in at)
    Nz = np.eye(2)-O@e@O@(z*z*np.eye(2)+1j*z*G*(H@H.T)); Ni = np.linalg.inv(Nz); k = H*np.exp(-z/6.0)
    return np.eye(2)+1j*np.pi*z*k.T@Ni@O@e@O@k
if __name__=='__main__':
    beta=3.0; t0,t=110.,220.; nb=1/np.expm1(beta*v); L0=(np.array([.5,.5]),np.array([.5,.5])); L1=(np.array([6.,15.]),np.array([9.,.4]))
    G = lambda c,s: np.exp(-(v-c)**2/(4*s*s))
    F1 = np.array([G(1.1,.06),1j*G(1.1,.06)*np.exp(3j*v)]); F2 = np.array([G(1.15,.06)*np.exp(-2j*v),-.4*G(1.0,.06)]); F3=np.array([0*v,G(2.3,.07)+0j])
    ip = lambda A,B: np.sum(np.conj(A)*B*dv)
    F1/=np.sqrt(ip(F1,F1).real); F2=F2-ip(F1,F2)*F1; F2/=np.sqrt(ip(F2,F2).real); F3=F3-ip(F1,F3)*F1-ip(F2,F3)*F2; F3/=np.sqrt(ip(F3,F3).real); FF=[F1,F2,F3]
    P=[packet(F,t0,t) for F in FF]; S=np.array([smat(z) if np.max(np.abs(np.array(FF)[:,:,i]))>1e-9 else np.eye(2) for i,z in enumerate(v)])
    E=np.eye(2)-np.einsum('nij,nkj->nik',S,np.conj(S)); print('min eigenvalue of 1-SS* %.2e; max|S-S^T| %.1e'%(np.linalg.eigvalsh(E)[:].min(),abs(S-S.transpose(0,2,1)).max()))
    dev=0
    for name,L in (('vacuum',L0),('excited',L1)):
        for a in range(3):
            for b in range(a,3):
                num,an=expect(P[b],P[a],(beta,)*3,L); th=np.einsum('in,nij,jn,n->',np.conj(FF[a]),E,FF[b],nb*dv)
                sc=np.sqrt(abs(np.einsum('in,nij,jn,n->',np.conj(FF[a]),E,FF[a],nb*dv)*np.einsum('in,nij,jn,n->',np.conj(FF[b]),E,FF[b],nb*dv)))
                dev=max(dev,abs(num-th)/sc,abs(an)/sc); print('%s <B%d* B%d> time evolution %.6e%+.6ei  theorem %.6e%+.6ei  |<BB>| %.1e'%(name,b+1,a+1,num.real,num.imag,th.real,th.imag,abs(an)))
    print('largest deviation relative to the diagonal size: %.2e'%dev)
    # commutators: [B_a,B_a^*]=1 must survive the splitting scheme
    c=[(-1j*sum(np.sum(np.conj(P[a][0][i])*P[a][1][i]-np.conj(P[a][1][i])*P[a][0][i]) for i in range(3))).real for a in range(3)]
    print('commutators (scheme check):',['%.8f'%abs(x) for x in c]); print('peak memory MB %.0f'%guard.peak()); print('RESULT done')
