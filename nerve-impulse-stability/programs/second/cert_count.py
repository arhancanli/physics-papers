# Part B: number of eigenvalues with Re lam >= sigma0, by the scalar non-local operator 1+A(lam) in L^infinity (weight exp(Kz/2)):
# operator form of Rouche's theorem (Gohberg-Sigal): compare with P A~(lam), P = interpolation on the grid, A~ = piecewise linear coefficients; everything by row sums.
# Criterion on every contour piece: e(z)+ |(1+M)^-1| eps < 1. Rounding and quadrature allowance DM for the rows of M (printed quadrature bound; see README).
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
from hh_bvp import *; from nonlocal_op import BS; import time; PH=3**1.22
DM=5e-6
class Cert(BS):
    def setup(s,eps,eL,eR,rK):
        mx=lambda f:np.maximum(np.abs(f[:-1]),np.abs(f[1:])); sp=lambda e:(e[0],e[1:4],e[4:7],e[7:10]); s.eg,s.eG,s.ey,s.eF=sp(eps.T); s.L=sp(eL); s.Rr=sp(eR); s.rK=rK
        s.gm=mx(s.g-s.c)+s.eg; s.Gm=np.array([mx(f) for f in s.G])+s.eG; s.Fm=np.array([mx(f) for f in s.F])+s.eF; s.ymin=np.array([np.minimum(f[:-1],f[1:]) for f in s.ga])-s.ey
        r=s.r; s.t={}
        for nm,E in (('L',s.L),('R',s.Rr)): s.t[nm]=dict(g=E[0],G=np.abs(r[1])+E[1],y=np.array(r[2])-E[2],F=np.abs(r[3])+E[3],eG=E[1],ey=E[2],eF=E[3])
        s.ginf=min((np.minimum(s.g[:-1],s.g[1:])-s.eg).min(),s.c-max(E[0] for E in (s.L,s.Rr)))
    def T(s,i,sig,src,sL,sR):  # positive Volterra operator: sup on cells, sup on the tails
        rt=sig+s.a+s.ymin[i]; rL=sig+s.a+s.t['L']['y'][i]; rR=sig+s.a+s.t['R']['y'][i]; assert rt.min()>0 and rL>0 and rR>0
        e=np.exp(-rt*s.h); g=src*(1-e)/rt; v=sL/rL; c=np.empty(s.n-1); tl=v
        for j in range(s.n-1): nw=v*e[j]+g[j]; c[j]=nw if nw>v else v; v=nw
        return c,tl,max(v,sR/rR)
    def E(s,k,w,wL,wR):  # int exp(-k|z-s|) w: nodes, cells, left tail, right tail
        n=s.n; e=np.exp(-k*s.h); m=w*(1-e)/k; r=np.empty(n); l=np.empty(n); r[0]=wL/k; l[-1]=wR/k
        for j in range(n-1): r[j+1]=r[j]*e[j]+m[j]
        for j in range(n-2,-1,-1): l[j]=l[j+1]*e[j]+m[j]
        return r+l,r[:-1]+l[1:]+2*w*(1-np.exp(-k*s.h/2))/k,max(l[0]+wL/k,2*wL/k),max(r[-1]+wR/k,2*wR/k)
    def Wp(s,sig,e,eL,eR):
        L,R=s.t['L'],s.t['R']; w=s.gm*e; l=L['g']*eL; r=R['g']*eR
        for i in range(3): c,a,b=s.T(i,sig,s.Fm[i]*e,L['F'][i]*eL,R['F'][i]*eR); w=w+s.Gm[i]*c; l+=L['G'][i]*a; r+=R['G'][i]*b
        return w,l,r
    def pre(s,sig):  # quantities that depend on sigma only
        if getattr(s,'sg',None)==sig: return
        s.sg=sig; L,R=s.t['L'],s.t['R']; o=np.ones(s.n-1); s.w0=s.Wp(sig,o,1.,1.); dw=s.eg.copy();dl=L['g'];dr=R['g']; w1=[0.*o,0.,0.]; w2=[0.*o,0.,0.]; row=0.*o; rl=rr=0.; col=np.zeros(s.n-1); 
        for i in range(3):
            O=s.T(i,sig,s.Fm[i],L['F'][i],R['F'][i]); d=s.T(i,sig,s.eF[i]+s.ey[i]*O[0],L['eF'][i]+L['ey'][i]*O[1],R['eF'][i]+R['ey'][i]*O[2])
            dw+=s.eG[i]*O[0]+s.Gm[i]*d[0]; dl+=L['eG'][i]*O[1]+L['G'][i]*d[1]; dr+=R['eG'][i]*O[2]+R['G'][i]*d[2]
            O2=s.T(i,sig,*O); O3=s.T(i,sig,*O2); g=(s.Gm[i],L['G'][i],R['G'][i]); row=row+s.Gm[i]*O[0]; rl+=g[1]*O[1]; rr+=g[2]*O[2]
            for j in range(3): w1[j]=w1[j]+g[j]*O2[j]; w2[j]=w2[j]+2*g[j]*O3[j]
            rt=sig+s.a+s.ymin[i]; v=R['G'][i]/(sig+s.a+R['y'][i]); ee=np.exp(-rt*s.h)
            for j in range(s.n-2,-1,-1): nw=v*ee[j]+s.Gm[i][j]*(1-ee[j])/rt[j]; col[j]+=s.Fm[i][j]*max(v,nw); v=nw
        cl=sum(L['F'][i]*max(L['G'][i],s.Gm[i].max())/(sig+s.a+min(L['y'][i],s.ymin[i].min(),R['y'][i])) for i in range(3))
        # left tail column sum: F small there, crude bound; right tail like rest
        # deviation from the rest operator W0 (constant coefficients): |W-W0| <= dev; used for the tails, where E*W0 is a convolution with known kernel
        mx=lambda f:np.maximum(np.abs(f[:-1]),np.abs(f[1:])); dv=s.gm.copy(); vl=L['g']; vr=R['g']
        for i in range(3):
            G0,y0,F0=abs(s.r[1][i]),s.r[2][i],abs(s.r[3][i]); o0=F0/(sig+s.a+y0); O=s.T(i,sig,s.Fm[i],L['F'][i],R['F'][i])
            dG=mx(s.G[i]-s.r[1][i])+s.eG[i]; dF=mx(s.F[i]-s.r[3][i])+s.eF[i]; dy=mx(s.ga[i]-y0)+s.ey[i]; d=s.T(i,sig,dF+dy*o0,L['eF'][i]+L['ey'][i]*o0,R['eF'][i]+R['ey'][i]*o0)
            dv+=dG*O[0]+G0*d[0]; vl+=L['eG'][i]*O[1]+G0*d[1]; vr+=R['eG'][i]*O[2]+G0*d[2]
        s.dev=(dv,vl,vr)
        s.dw=(dw,dl,dr); s.w1=w1; s.w2=w2; s.N=np.sqrt(max(row.max(),rl,rr)*max(col.max(),cl,rr))*(1+1e-9)
    def seg(s,l0,l1,M0,M1,B,EB):
        d=abs(l1-l0); sig=min(l0.real,l1.real); s.pre(sig); k0,_=s.kap(l0); dk=s.K*d/k0.real; k=max(k0.real-dk,np.sqrt(s.K*(s.K/4+sig+s.c)))*(1-1e-9); kl=max(abs(k0)-dk,k); kh=abs(k0)+dk; q=s.K/(2*kl)*(1+1e-9)
        w,wl,wr=s.w0; _,cell,tL,tR=s.E(k,w,wl,wr); _,dA,_,_=s.E(k,*s.dw); lm=max(abs(l0),abs(l1)); wm=max(w.max(),wl,wr); w1m=max(s.w1[0].max(),s.w1[1],s.w1[2])
        kt=s.rK/s.K*(2*q/k)*(wm*(1+(s.K/2+lm+s.c)*2*q/k)+s.K/2*w1m)*1.001; e=s.h**2/8*(kh**2*q*cell+s.K*w)+q*dA+kt+DM; tL,tR=q*tL+kt,q*tR+kt
        if max(tL,tR)>.25:  # better tail bound: L1 norm of the rest kernel (with its cancellation) at l0, Lipschitz in lam, plus the deviation
            kn=s.kern(l0,sig,k,q)+d*s.klip(sig,k,q); _,_,vL,vR=s.E(k,*s.dev); tL,tR=min(tL,kn+q*vL+kt),min(tR,kn+q*vR+kt)
        nd=q*s.E(k,*s.Wp(sig,e,tL,tR))[0]+DM; aB=np.abs(B); infl=(aB@nd).max(); nB=aB.sum(1).max()
        m2=2*q**3*s.E(k,*s.E(k,*s.E(k,w,wl,wr)[1:])[1:])[0]+2*q*q*s.E(k,*s.E(k,*s.w1)[1:])[0]+q*s.E(k,*s.w2)[0]
        X=B@(M1-M0); rem=d*d/8*(aB@m2).max(); q0=np.abs(X).sum(1).max()+rem+EB+4*nB*DM
        dh=np.sqrt(np.gradient(s.x)); f=np.linalg.norm(dh[:,None]*X/dh)+1e-6; tot=max(e.max()+infl/(1-q0),tL,tR) if q0<1 else 9.
        return q0,f,tot,X.trace().imag,e.max(),infl,max(tL,tR),nB
    def kern(s,lam,sig,k,q):  # upper bound of int |k0(x)|dx, k0 = E * sum G_iF_i exp(-r_i x)1_{x>0} at rest: midpoint value + half cell times a bound of |k0'|
        kp,qq=s.kap(lam); r=[lam+s.a+s.r[2][i] for i in range(3)]; gf=[s.r[1][i]*s.r[3][i] for i in range(3)]; dx=.004; X=40/min(k,min(z.real for z in r)); x=np.arange(dx/2,X,dx)
        pos=sum(gf[i]*((np.exp(-r[i]*x)-np.exp(-kp*x))/(kp-r[i])+np.exp(-r[i]*x)/(kp+r[i])) for i in range(3)); neg=abs(sum(gf[i]/(kp+r[i]) for i in range(3)))/kp.real
        # midpoint rule for |k0|: error <= dx/2*int|k0'| and int|k0'| <= |kap| L1, L1 >= int|k0|; twice that bound is used
        ab=sum(abs(gf[i])/r[i].real for i in range(3)); L1=2/k*ab; return float(abs(qq)*(np.abs(pos).sum()*dx+neg+dx*abs(kp)*L1+1e-9))*(1+1e-9)
    def klip(s,sig,k,q): return sum(abs(s.r[1][i]*s.r[3][i])*(q*q*(2/k)**2/(sig+s.a+s.r[2][i])+q*(2/k)/(sig+s.a+s.r[2][i])**2) for i in range(3))
    def quad(s,lam):  # bound of the Gauss error relative to the size of the integrand
        n=len(s.xi); k,_=s.kap(lam); best=9.
        for rho in (4,6,8,12,16,24,40):
            t=(1+(rho+1/rho)/2)/2; ym=(np.maximum(s.ga[:,:-1],s.ga[:,1:])+2*t*np.abs(np.diff(s.ga))).max(0)  # |y|,|h-y| <= h t on the Bernstein ellipse; integrand entire
            ex=(abs(lam+s.a)+abs(k)+ym)*s.h*t; best=min(best,64/15*rho**(-2.*n)/(1-rho**-2.)*np.exp(ex.max())*(1+2*t)**3)
        q=abs(s.K/(2*k)); return 3*best*q*((s.h*s.gm).sum()+sum((s.h*s.Gm[i]).sum()*(s.h*s.Fm[i]).sum() for i in range(3)))  # row-sum error: all propagators <= 1
def ess(prof,s0):   # rest state: roots of the symbol for Re lam >= s0
    from cert_profile import restarb,coefS,S,ctx,arb,up; ctx.prec=80; R=restarb(); ctx.cap=1; c=[z[0] for z in coefS([S([a]) for a in R])]; K=arb(float(prof['K']),float(prof['rK'])); g=c[0]; GF=[c[1+i]*c[7+i] for i in range(3)]; y=c[4:7]; s0=arb(s0)
    # (i) Re rho=0: matrix [[-(g+kk),-G],[F,-gam]]-s0 must be Hurwitz for kk>=0; coefficients as polynomials in kk
    from flint import arb_poly as Po
    a=[y[i]+s0 for i in range(3)]; e1=a[0]+a[1]+a[2]; e2=a[0]*a[1]+a[0]*a[2]+a[1]*a[2]; e3=a[0]*a[1]*a[2]; G0=Po([g+s0,1])
    p3=G0+Po([e1]); p2=G0*e1+Po([e2+GF[0]+GF[1]+GF[2]]); p1=G0*e2+Po([e3+GF[0]*(a[1]+a[2])+GF[1]*(a[0]+a[2])+GF[2]*(a[0]+a[1])]); p0=G0*e3+Po([GF[0]*a[1]*a[2]+GF[1]*a[0]*a[2]+GF[2]*a[0]*a[1]]); H=p3*p2*p1-p1*p1-p3*p3*p0
    low=min(float(z.lower()) for p in (p3,p2,p1,p0,H) for z in p.coeffs()); 
    # (ii) Re rho=K/2: sum |G_iF_i|/(s0+K/2+gam_i) < K/4+g+s0
    con=sum(up(GF[i])/float((s0+K/2+y[i]).lower()) for i in range(3) if not GF[i]>0)/float((K/4+g+s0).lower())  # on Re rho=K/2 terms with G_iF_i>0 have positive real part
    assert all((s0+K/2+y[i])>0 for i in range(3)) and (K/4+g+s0)>0; print('rest state: smallest Hurwitz coefficient %.4f; weighted line (<1) %.4f; -gam_h = %.5f'%(low,con,-float(y[2].mid()))); return low>0 and con<1
# change of K inside its interval (kt in seg): dA/dK = (1/K)[E-(K/2+lam+c)E*E]W + (1/2)E sum G_i T_i T_i F_i, norms by row sums
def count(b,s0=-.4,loose=False,tq=.3,verbose=True,right=None,tmax=200):
    t0=time.time(); I=np.eye(b.n); b.pre(s0); N=b.N; top=N*1.001+.01; hi=max(-b.K/4-b.ginf+N,1.)
    for it in range(30):
        b.pre(hi); nw=max(-b.K/4-b.ginf+b.N,1.)
        if hi-nw<.05: break
        hi=hi-.5*(hi-nw)
    b.pre(hi); hi=hi+.01; ok=hi>-b.K/4-b.ginf+b.N
    print('nodes %d; numerical range: |Im| <= %.2f, Re <= %.2f (%s); contour [%.2f, %.2f] x [-%.2f, %.2f]'%(b.n,N,hi,ok,s0,hi,top,top))
    path=[complex(hi,0),complex(hi,top),complex(s0,top),complex(s0,0)]; tot=0.; worst=0.; wq=wf=0.; np_=0; gq=b.quad(path[0]); lst=[]
    lam=path[0]; M0=b.M(lam); st=2.
    for c in range(3):
        u=(path[c+1]-path[c])/abs(path[c+1]-path[c]); 
        while True:
            sg0,_=np.linalg.slogdet(I+M0); B=np.linalg.inv(I+M0); EB=np.abs(I-B@(I+M0)).sum(1).max()+1e-9*np.abs(B).sum(1).max()
            while True:
                rest=abs(path[c+1]-lam); l1=path[c+1] if st>=rest*.999 else lam+st*u; M1=b.M(l1); r=b.seg(lam,l1,M0,M1,B,EB)
                if r[0]<.6 and r[1]<.8 and (r[2]<1 or loose): break
                st=min(st,rest)/2
                if st<2e-3: print('REFUSED at lam',lam,'q0 %.3f f %.3f total %.3f e %.3f infl %.3f tail %.3f |inv| %.1f'%(r[0],r[1],r[2],*r[4:])); return None
            sg1,_=np.linalg.slogdet(I+M1); inc=np.angle(sg1/sg0); inc+=2*np.pi*np.round((r[3]-inc)/2/np.pi); err=-np.log(1-r[1])-r[1]+1e-6
            if abs(inc-r[3])>err or err>2.8: print('REFUSED: phase at',lam,inc,r[3],err); return None
            tot+=inc; np_+=1; gq=max(gq,b.quad(l1)); lst.append((r[2],lam,r))
            if r[2]>worst: worst=r[2]; wl=(lam,r)
            wq=max(wq,r[0]); wf=max(wf,r[1]); lam,M0=l1,M1; st=min(st*min(2.,max(.5,tq/max(r[0],1e-3))),4.); peak()
            if l1==path[c+1]: break
            if time.time()-t0>tmax: print('time limit at',lam); return None
    k=tot/np.pi; r=wl[1]; print('pieces %d; worst criterion %.4f at lam=%s (e %.4f, influence %.4f, tail %.4f, q0 %.3f, |inverse| %.1f); max q0 %.3f, max Frobenius %.3f; Gauss error of a row <= %.1e'%(np_,worst,np.round(wl[0],3),r[4],r[5],r[6],r[0],r[7],wq,wf,gq)); print('RESULT: argument change on the upper half %.9f pi -> eigenvalues with Re >= %.3f: %d%s; time %.0f s peak %.0f MB'%(k,s0,round(k),'' if ok and abs(k-round(k))<1e-6 and gq<4e-6 else ' (NOT ACCEPTED)',time.time()-t0,peak()),flush=True); return round(k)
def loadcert():
    p=np.load(D+'/data/profile_cert%s.npz'%CFG['tag']); c,r=p['c'].copy(),p['rest']
    if os.environ.get('DAMAGE'): lo,hi=[float(t) for t in os.environ['DAMAGE'].split(',')]; w=(p['x']>lo)&(p['x']<hi); c[8,w]*=-1; print('CONTROL: sign of the m-coupling reversed for %g<z<%g ms, %d nodes'%(lo,hi,w.sum()))
    sp=lambda e:(e[0],e[1:4],e[4:7],e[7:10]); b=Cert(p['x'],sp(c),(r[0],r[1:4],r[4:7],r[7:10]),float(p['K']),nq=20); b.setup(p['eps'],p['eL'],p['eR'],float(p['rK'])); return b,p
if __name__=='__main__':
    for s0 in [float(a) for a in sys.argv[1:]] or [-.4]:
      b,p=loadcert(); print('essential spectrum left of the line and exactly one root to the right of K/2:', ess(p,s0) if s0<=0 or PULSE!='fast' else 'follows from the line Re = -0.4'); count(b,s0)
