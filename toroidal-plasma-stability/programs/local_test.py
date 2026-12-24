# Floating point: necessary local tests: Mercier criterion (own averaging of the n->infinity equation) and the ballooning equation
# along field lines, all surfaces, 9 values of the ballooning angle. d/ds(|k|^2/B^2 X')+2(Bxk.grad p)(Bxk.kappa)/B^4 X=0, dx/ds=B, k=grad alpha.
import os, sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, resource, sys
from equilibrium import Eq
def deriv(e,R,Z):   # B, its R- and Z-derivatives, grad of p+B^2/2
    x=R*R-1; r=R*R; w=e.w2(r); Y=e.Y(x); pR,pZ=e.dpsi(R,Z); psi=e.psi(R,Z); F=e.F(psi); Fp=-e.A/F
    pRR=2*(e.al*Z*Z+x*Y)+2*R*2*R*(e.k2/2+e.d/r); pRZ=4*R*e.al*Z; pZZ=2*w      # U''=k2/2+d/r
    BR,BZ,Bt=pZ/R,-pR/R,F/R; a=(pRZ/R-pZ/R**2,-pRR/R+pR/R**2,Fp*pR/R-F/R**2); b=(pZZ/R,-pRZ/R,Fp*pZ/R)   # d(BR,BZ,Bt)/dR, /dZ
    gR=-e.P*pR+BR*a[0]+BZ*a[1]+Bt*a[2]; gZ=-e.P*pZ+BR*b[0]+BZ*b[1]+Bt*b[2]; return (BR,Bt,BZ),a,b,(pR,pZ),(gR,gZ)
def rhs_line(e,R,Z,kR,kZ):
    B,a,b,gp,g=deriv(e,R,Z); # B.grad alpha=0 with alpha=phi+...: d/ds k_R=-(dR BR kR+dR BZ kZ+dR(Bt/R))
    return B[0],B[2],-(a[0]*kR+a[1]*kZ+a[2]/R-B[1]/R**2),-(b[0]*kR+b[1]*kZ+b[2]/R)
def quant(e,R,Z,kR,kZ):
    B,a,b,gp,g=deriv(e,R,Z); kt=1/R; B2=B[0]**2+B[1]**2+B[2]**2; k2=kR**2+kt**2+kZ**2
    cr=lambda qR,qt,qZ:(B[1]*qZ-B[2]*qt, B[0]*qt-B[1]*qR)      # (B x q)_R=Bt qZ-BZ qt ; (B x q)_Z=BR qt-Bt qR
    c=cr(kR,kt,kZ); bp=-e.P*(c[0]*gp[0]+c[1]*gp[1]); bk=(c[0]*g[0]+c[1]*g[1])/B2; gp2=gp[0]**2+gp[1]**2; Q=(kR*gp[0]+kZ*gp[1])/gp2
    KR,KZ=kR-Q*gp[0],kZ-Q*gp[1]; cK=cr(KR,kt,KZ); cP=cr(gp[0],0,gp[1]); b0=(cK[0]*g[0]+cK[1]*g[1])/B2; b1=(cP[0]*g[0]+cP[1]*g[1])/B2
    return k2/B2,2*bp*bk/B2**2,B2/gp2,Q,2*bp*b0/B2**2,2*bp*b1/B2**2,B[0]*kR+B[1]*kt+B[2]*kZ
def start(e,sr,th0=0.0):   # outer midplane; k perpendicular to B, k_phi=1/R, radial part th0
    R,Z,*_=e.surf(sr,0*sr); B,*_=deriv(e,R,Z); return R,Z,th0+0*sr,-(B[1]/R)/B[2]
def period(e,sr):  # poloidal period in s by event: angle variable accumulates 2 pi
    R,Z,kR,kZ=start(e,sr); N=4000; est=2*np.pi/np.sqrt(8*e.axis_coef*2)*3; 
    y=np.array([R,Z]); T=np.zeros_like(sr); h=est/N; done=np.zeros(len(sr),bool); zold=Z.copy(); s=0
    f=lambda y:np.array(deriv(e,y[0],y[1])[0])[[0,2]]
    for i in range(40*N):
        k1=f(y);k2=f(y+h/2*k1);k3=f(y+h/2*k2);k4=f(y+h*k3); yn=y+h/6*(k1+2*k2+2*k3+k4); s+=h
        cross=(~done)&(y[1]>0)&(yn[1]<=0)&(yn[0]>1)      # Z decreases at the outboard side: returns from above
        if cross.any():   # Newton back to Z=0
            yy=yn[:,cross]; ds=0*yy[0]
            for _ in range(4):
                BZ=f(yy)[1]; dl=-yy[1]/BZ; kk1=f(yy); kk2=f(yy+dl/2*kk1); kk3=f(yy+dl/2*kk2); kk4=f(yy+dl*kk3); yy=yy+dl/6*(kk1+2*kk2+2*kk3+kk4); ds+=dl
            T[cross]=s+ds; done|=cross
        y=yn
        if done.all(): return T
def rk(e,y,h,extra=None):
    f=lambda y:np.array(rhs_line(e,*y)); k1=f(y);k2=f(y+h/2*k1);k3=f(y+h/2*k2);k4=f(y+h*k3); return y+h/6*(k1+2*k2+2*k3+k4)
def mercier(e,sr,N=1200):
    T=period(e,sr); h=T/N; y=np.array(start(e,sr)); qs=[quant(e,*y)]
    for i in range(N): y=rk(e,y,h); qs.append(quant(e,*y))
    q=np.array(qs); closed=np.hypot(y[0]-start(e,sr)[0],y[1]).max(); G,Q,d0,d1=q[:-1,2],q[:,3],q[:-1,4],q[:-1,5]; perp=abs(q[:,6]).max()
    # spectral antiderivative of d1 (periodic), derivative of the periodic part of Q
    qd=(Q[-1]-Q[0])/T; s=np.arange(N)[:,None]*h; per=Q[:-1]-qd*s; k=np.fft.fftfreq(N,1/N)[:,None]; w=2j*np.pi*k/T; mean1=abs(d1.mean(0)).max()/abs(d1).max()
    Qp=qd+np.fft.ifft(w*np.fft.fft(per,axis=0),axis=0).real; w[0]=1; E=np.fft.fft(d1,axis=0)/w; E[0]=0; E=np.fft.ifft(E,axis=0).real
    res=[]
    for sh in (0.0,1.7):
        E1=E+sh; a,b,c,ee,dd=G.mean(0),(G*E1).mean(0),(G*E1*E1).mean(0),(Qp*E1).mean(0),d0.mean(0); det=-b*(b-qd)+a*(c+dd-ee); res.append(0.25-det/qd**2)
    # q from the field line: q=(1/2pi) int F/R^2 ds ; magnetic shear
    y=np.array(start(e,sr)); qq=0
    for i in range(N): qq=qq+np.sqrt(e.F2-2*e.A*e.pb*sr**2)/y[0]**2*h; y=rk(e,y,h)
    return res[0],abs(res[0]-res[1]).max(),qq/(2*np.pi),T,closed,perp,mean1,qd
def balloon(e,sr,T,nper=30,th=9,N=320):
    # integrate from the symmetric start point th0 (inside one period, both by start angle and radial k): X=0 at -S, count zeros up to +S
    ntheta=th; qd=mercier(e,sr,600)[7]; zer=np.zeros((len(sr),th),int); SR=np.repeat(sr,th); h=np.repeat(T,th)/N; qdr=np.repeat(qd,th)
    j=np.tile(np.arange(th),len(sr)); R,Z,kR0,kZ0=start(e,SR); B,a,b,gp,g=deriv(e,R,Z)
    # Q at s=-S so that Q vanishes at s=(j/th) T (all inequivalent positions of the ballooning angle), using the secular rate
    S=nper*np.repeat(T,th); Q0=-qdr*(S+ (j/th)*np.repeat(T,th)); y=np.array([R,Z,Q0*gp[0],kZ0]); X=0*R; Y=1+0*R; cnt=np.zeros(len(R),int); f=lambda y:np.array(rhs_line(e,*y))
    for i in range(int(2*nper+1)*N):
        k1=f(y); y2=y+h/2*k1; k2=f(y2); y3=y+h/2*k2; k3=f(y3); y4=y+h*k3; k4=f(y4); yn=y+h/6*(k1+2*k2+2*k3+k4); ym=y+h/2*(k1+2*k2+2*k3+k4)/6
        A=[quant(e,*v)[:2] for v in (y,ym,yn)]; F=lambda X,Y,q:(Y/q[0],-q[1]*X)
        a1=F(X,Y,A[0]); a2=F(X+h/2*a1[0],Y+h/2*a1[1],A[1]); a3=F(X+h/2*a2[0],Y+h/2*a2[1],A[1]); a4=F(X+h*a3[0],Y+h*a3[1],A[2])
        Xn=X+h/6*(a1[0]+2*a2[0]+2*a3[0]+a4[0]); Yn=Y+h/6*(a1[1]+2*a2[1]+2*a3[1]+a4[1])
        if i>0: cnt+=(X*Xn<0)
        m=np.maximum(abs(Xn),abs(Yn)); sc=np.where(m>1e8,1e-8,1); X,Y,y=Xn*sc,Yn*sc,yn
    return cnt.reshape(len(sr),th)
if __name__=="__main__":
    sr=np.array([.05,.2,.35,.5,.65,.8,.9,.96,1.0])
    for n in 'ABC':
        e=Eq(n); D,inv,q,T,cl,pe,m1,qd=mercier(e,sr); print(n,'checks: line closes %.0e, k.B %.0e, mean geodesic term %.0e, invariance %.0e'%(cl,pe,m1,inv))
        print('  s^1/2',sr); print('  q   ',np.round(q,3)); print('  Mercier D (stable if >0; 1/4 = no pressure)',np.round(D,3))
        c=balloon(e,sr,T); print('  ballooning: zeros on 61 poloidal turns, 9 angles: max per surface',c.max(1),'total',c.sum()); sys.stdout.flush()
        a,b=0.02,1.0      # lower F0^2 : Mercier limit near the axis and at the edge
        for tgt in (.05,.5,1.0):
            lo,hi=0.15*e.F2min,e.F2min
            for _ in range(14):
                m=(lo+hi)/2; ok=mercier(Eq(n,F2=m),np.array([tgt]),400)[0][0]>0; lo,hi=(lo,m) if ok else (m,hi)
            print('  Mercier limit at s=%.2f: F0^2=%.2f, q0=%.3f'%(tgt,hi,Eq(n,F2=hi).q0))
        for fac in (0.35,0.25):      # control: must become unstable
            ee=Eq(n,F2=e.F2min*fac); DD=mercier(ee,sr); c=balloon(ee,sr,DD[3],nper=12); print('  control F0^2 x %.2f q0=%.3f: Mercier'%(fac,ee.q0),np.round(DD[0],2),'zeros',c.max(1)); sys.stdout.flush()
    print('RESULT local_test done, rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
