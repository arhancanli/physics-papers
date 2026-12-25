# static dipole matrix by Ewald sums (eta^2=pi): M(K,0) = -4 pi sum_G e^{-Q^2/4 pi} QQ^T/Q^2 + sum_{R!=0} cos(K.R) V(R) + 4 pi/3, V = Hess(erfc(eta R)/R)
# certifies on grids with derivative bounds: (1) largest eigenvalue over the zone, (2) second derivative of T_E = M + 4 pi e^{-K^2/4 pi} KK^T/K^2 for |K|<=KAP, (3) c(K)-4 pi/K^2 <= -0.63
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(90)
import numpy as np
from math import pi,sqrt,erfc,exp
KAP=0.5; ET=sqrt(pi)
r=np.arange(-6,7); g=np.array(np.meshgrid(r,r,r,indexing='ij')).reshape(3,-1).T; q=(g**2).sum(1); Z=g[(q>0)&(q<=30)].astype(float)
Rn=np.sqrt((Z**2).sum(1)); G=2*pi*Z
E1=np.array([erfc(ET*x) for x in Rn]); E2=np.exp(-pi*Rn**2)*2*ET/sqrt(pi)
A=E1/Rn**3+E2/Rn**2; B=3*E1/Rn**5+E2*(3/Rn**4+2*pi/Rn**2)       # V = -A 1 + B RR^T
V=-A[:,None,None]*np.eye(3)+B[:,None,None]*np.einsum('ia,ib->iab',Z,Z)
Vn=np.maximum(abs(A),abs(B*Rn**2-A))
SELF=4*pi/3                                                       # 4 eta^3/(3 sqrt pi)
def H(Q):
    q2=(Q**2).sum(-1); return 4*pi*np.exp(-q2/(4*pi))[...,None,None]*np.einsum('...a,...b->...ab',Q,Q)/q2[...,None,None]
def TE(K): return SELF*np.eye(3)-H(K+G).sum(0)+np.einsum('i,iab->ab',np.cos(Z@K),V)
def d2T(K):                                                       # exact second derivatives D[c,d,a,b]
    Q=K+G; q2=(Q**2).sum(1); I=np.eye(3); c=1/(4*pi); e=np.exp(-c*q2)
    f=4*pi*e/q2; f1=-f*(c+1/q2)*2; f2=4*f*((c+1/q2)**2+1/q2**2)      # f(q2): grad = f1 Q, hess = f1 1 + f2 QQ
    QQ=np.einsum('ia,ib->iab',Q,Q)
    D=np.einsum('i,cd,iab->cdab',f1,I,QQ)+np.einsum('i,icd,iab->cdab',f2,QQ,QQ)
    t=np.einsum('i,ic,da,ib->cdab',f1,Q,I,Q); t=t+t.transpose(0,1,3,2); D+=t+t.transpose(1,0,2,3)
    D+=f.sum()*(np.einsum('ca,db->cdab',I,I)+np.einsum('cb,da->cdab',I,I))
    return -D-np.einsum('i,ic,id,iab->cdab',np.cos(Z@K),Z,Z,V)
def n2(D):                                                        # upper bound of sup |D[e,e,x,x]| (two flattenings)
    a=np.linalg.norm(D.reshape(9,9),2); b=np.linalg.norm(D.transpose(0,2,1,3).reshape(9,9),2); return min(a,b)
if __name__=='__main__':
    from crystal import Crystal
    cr=Crystal(0.2); K=np.array([.3,-.2,.4]); e=np.array([.6,0,.8]); h=1e-3
    M=lambda K: TE(K)-H(K[None])[0]
    print('Ewald against the other static formula:',abs(M(K)-cr.static(K)).max(),abs(M(K+2)-cr.static(K+2)).max())
    fd=(TE(K+h*e)+TE(K-h*e)-2*TE(K))/h**2; print('second derivative check',abs(fd-np.einsum('cdab,c,d->ab',d2T(K),e,e)).max(), ' T(0)-4pi/3:',abs(TE(np.zeros(3))-4*pi/3*np.eye(3)).max())
    # third derivative bound for |K|<=KAP+0.02 (Cauchy, radius rho): |H(Q+te)|<=((Q+rho)/(Q-rho))^2 e^{-(Q-rho)^2/4pi}, Q>=2 rho
    s3=1e9
    for rho in (1.5,2,2.4,2.8):
        q=2*pi*Rn-KAP-.02; s=4*pi*(6/rho**3)*(((q+rho)/(q-rho))**2*np.exp(-(q-rho)**2/(4*pi))).sum(); s3=min(s3,s)
    s3+=(Rn**3*Vn).sum(); s3+=1e-3
    st=0.02; ax=np.arange(0,KAP+st,st); pts=[(a,b,c) for a in ax for b in ax if b<=a for c in ax if c<=b and a*a+b*b+c*c<=(KAP+st)**2]
    vals=[n2(d2T(np.array(p))) for p in pts]; m=max(vals); L2=m+s3*st*sqrt(3)/2
    print(f'second derivative of T_E: at 0 {n2(d2T(np.zeros(3))):.4f}, grid max {m:.4f} ({len(pts)} points), third-derivative bound {s3:.2f}, certified <= {L2:.4f}')
    tr=max(np.linalg.norm(TE(np.array(p))-4*pi/3*np.eye(3),2)/max(np.dot(p,p),1e-9) for p in pts[1:]); print('largest |T_E-4pi/3|/K^2 on the grid',round(tr,4))
    # zone: largest eigenvalue. lambda(K+d) <= lambda(K)+|d| L1(K)+ d^2/2 L2'
    def L1(K):
        Q=K+np.vstack([G,np.zeros(3)]); q=np.sqrt((Q**2).sum(1)); return (4*pi*np.exp(-q*q/(4*pi))*np.sqrt((q/(2*pi))**2+1/q**2)).sum()+(Rn*Vn).sum()
    # adaptive: a cube with centre K and half diagonal d is done if lambda(K)+d L1+d^2/2 L2' <= CS, else cut into 8
    CS=5.45; h0=pi/16; todo=[((i+.5)*h0,(j+.5)*h0,(l+.5)*h0,h0) for i in range(16) for j in range(i+1) for l in range(j+1)]; cnt=0; small=9
    while todo:
        a,b,c,h=todo.pop(); K=np.array([a,b,c]); k=np.linalg.norm(K); d=h*sqrt(3)/2
        if k+d<=KAP: continue
        if k>2*d:
            cnt+=1; lam=np.linalg.eigvalsh(TE(K)-H(K[None])[0])[-1]
            l2=4*pi*(.16+(k/(2*pi))**2+.32+2/(k-d)**2)+107   # G=0 term, rest <= S2 <= 107 (printed below)
            if lam+d*L1(K)+d*d/2*l2<=CS: small=min(small,h); continue
        assert h>1e-3,(K,h)
        q=h/4; todo+=[(a+x*q,b+y*q,c+z*q,h/2) for x in (-1,1) for y in (-1,1) for z in (-1,1)]
    qz=np.maximum(2*pi*Rn/2,pi)                                # |K+G|>=|G|/2 and >=pi in the zone
    S2=4*pi*(np.exp(-qz**2/(4*pi))*(.16+(qz/(2*pi))**2+.32+2/qz**2)).sum()+(Rn**2*Vn).sum()
    print(f'zone: {cnt} cubes, smallest side {small:.4f}: largest eigenvalue of M(K,0) <= {CS} for |K|>={KAP}; |K|<={KAP}: <= {4*pi/3+L2/2*KAP**2:.4f}; S2 (crude) {S2:.1f}')
    # c(K)-4pi/K^2 : Ewald: sum_{G!=0} 4pi e^{-Q^2/4pi}/Q^2 - 4 pi(1-e^{-K^2/4pi})/K^2 + sum_R cos(K.R) erfc(eta R)/R - 2 eta/sqrt(pi)
    best=-9
    ax=np.arange(0,pi+.1,.1)
    for a in ax:
        for b in ax[ax<=a+1e-9]:
            for c in ax[ax<=b+1e-9]:
                K=np.array([a,b,c]); Q=K+G; q2=(Q**2).sum(1); k2=K@K
                val=(4*pi*np.exp(-q2/(4*pi))/q2).sum()-(4*pi*(1-exp(-k2/(4*pi)))/k2 if k2>0 else 1)+(np.cos(Z@K)*E1/Rn).sum()-2
                q=np.sqrt(q2); l=(4*pi*np.exp(-q2/(4*pi))*(1/(2*pi*q)+2/q**3)).sum()+E1.sum()+0.45
                best=max(best,val+.0867*l)
    print(f'c(K)-4 pi/K^2 over the zone <= {best:.4f} (needed: <= -0.63)')
    # Lemma 4(a): field of the lattice of lines: conj(E) = 2(1-S)/z, S = pi|z|^2 + sum G_{4k} z^{4k}; |1-S|<=1 for 1/2<=|z|, |x|,|y|<=1/2
    G4=[3.15121200215,4.25577303537,3.93884901282,4.01569503381]; h=.002; xs=np.arange(0,.5+h,h); X,Yy=np.meshgrid(xs,xs); z=X+1j*Yy; ab=abs(z)
    Sz=pi*ab**2+sum(g*z**(4*k+4) for k,g in enumerate(G4)); reg=(ab>=.5-h)&(ab<=.7072+h)
    lip=2*pi*.71+sum(g*(4*k+4)*.71**(4*k+3) for k,g in enumerate(G4))+1; tail=4.1*sum(.71**(4*k) for k in range(5,60))
    print(f'line lattice: |1-S| <= {abs(1-Sz)[reg].max()+lip*h+tail:.3f} for |z|>=1/2 (needed <= 1); S at the corner {pi/2+sum(g*(-.25)**(k+1) for k,g in enumerate(G4)):.5f}')
    print('MB',round(guard.mem()))
