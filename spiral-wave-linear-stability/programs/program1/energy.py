"""Energy estimate for large n (n>=96), all angular modes j (m=n+j), for r below the start of the core or tail part.  usage: energy.py POTS SER A|B [bad]   (A: 96<=n<=139, tau=1.8; B: n>=140, tau=1)
-Re<P y,(1+iB)y> >= (1-th)|D y|^2 + <Q y,y>, B=diag(b_j), Q(r)=diag(mu_j-p0^2(1+b_j^2/th)+Re lam0-(om j-Im lam0) b_j)-Herm((1-iB)F(r,lam0)), F=f_u+f_v K, mu_j(r)=min over the allowed n of (n+j)^2/r^2,
p0=eta+tau = largest slope of the weight. Allowed pairs (n,r): 96<=n<=139, r<=n/4.9-.5 and n>=140, r<=n/lm+10.5.
Result: Q>=c for all r, all allowed n, all lam0 in [-.1,12]x[-om/2,om/2] (Cholesky on pieces in r and squares in lam0; r<2 and r>44 separately)."""
import sys, time, numpy as np
P=np.load(sys.argv[1]); S=np.load(sys.argv[2]); SET=sys.argv[3]; bad=len(sys.argv)>4; om=float(P["om"]); LP=int(P["LP"]); eta,th,lm,J=.8,.7,4.8275,110; tau,c0=(1.8,3.) if SET=="A" else (1.,2.); p0=eta+tau; j=np.arange(-J,J+1); b=-np.clip(j/12,-1,1); t0=time.time(); U=2.**-53
fu,fv=20.75,10.45; n30=np.arange(30); x30,w30=np.polynomial.legendre.leggauss(30); PL=np.array([np.polynomial.legendre.legval(x30,np.eye(30)[n]) for n in n30]); ER=float(P["er"].max(0).sum()*1.2)+2e-5
def fidx(LP): i=j[:,None]-j[None]+LP; ok=np.abs(i-LP)<=LP; return np.where(ok,i,2*LP+1)
ix=fidx(LP); pad=lambda z: np.r_[z,0.]
nmin=(lambda r: max(96.,4.9*(r+.5))) if SET=="A" else (lambda r: max(140.,lm*(r-10.5)))
def mu(r0,r1): return np.maximum(nmin(r0)+j,0.)**2/r1**2     # lower bound for r0<=r<=r1: nmin does not fall with r, n+j may be replaced by its positive part
s2=np.sqrt(1+b.max()**2); e_=np.abs(j)>J-LP
def test(F,m,x0,h,y0,hy,dF):                               # Q-c0>0 for |Re lam0-x0|<=h, |Im lam0-y0|<=hy, |F-F(centre)|<=dF
    fs=(fu+fv/(1+x0-h))*s2; Q=np.diag(m-p0**2*(1+b*b/th)+(x0-h)-om*j*b+np.minimum((y0-hy)*b,(y0+hy)*b)-c0-dF*s2-e_*fs)-.5*(F+F.conj().T); n=len(Q); d=np.abs(np.diag(Q)); err=1e-12*(d.max()+100)
    try: np.linalg.cholesky(Q-err*np.eye(n)); return True
    except np.linalg.LinAlgError: return False
def outside(m1,x0): fs=(fu+fv/(1+x0))*s2; return m1-2*fs                    # modes |j|>J: diagonal at least m1
tot=0; least=9.
def region(p,q,dfun,mfun,xa,xb,name):                      # p(x),q(x): Fourier coefficients at the centre, dfun(x,d): l1 bounds of their variation, mfun: mu on the piece
    global tot,least; st=[(xa,xb,-.1,12.,-om/2,om/2)]
    while st:
        a,e,x0,x1,y0,y1=st.pop(); xc,dx=(a+e)/2,(e-a)/2; h,hy=(x1-x0)/2,(y1-y0)/2; k=1/(1+x0); dl=np.hypot(h,hy); vp,vq=dfun(xc,dx); c=complex(x0+h,y0+hy); K=1/(1+c-1j*om*j); dK=dl*k/(1+x0+h); dF=vp+vq*k+fv*dK+ER; tot+=1
        if dF<9: F=(pad(p(xc))[ix]+pad(q(xc))[ix]*K)*(1.8 if bad else 1.); G=(1-1j*b)[:,None]*F; good=test(G,mfun(a,e),x0+h,h,y0+hy,hy,dF)
        else: good=False
        if good: continue
        if dx<1e-3 or dl<1e-3 or tot>150000: print("RESULT energy %s: FAIL near r-piece [%.3f,%.3f], lam0 %s"%(name,a,e,c)); sys.exit(1)
        if vp+vq*k>fv*dK+(2*h if x0>0 else h): st+=[(a,xc,x0,x1,y0,y1),(xc,e,x0,x1,y0,y1)]
        elif h>1.5*hy: st+=[(a,e,x0,x0+h,y0,y1),(a,e,x0+h,x1,y0,y1)]
        elif hy>1.5*h: st+=[(a,e,x0,x1,y0,y0+hy),(a,e,x0,x1,y0+hy,y1)]
        else: st+=[(a,e,x0+u*h,x0+u*h+h,y0+v*hy,y0+v*hy+hy) for u in (0,1) for v in (0,1)]
def supn(C):                                             # sup over theta of each Legendre coefficient: 4096 points and the bound of the second derivative between them
    z=np.zeros((len(C),4096),complex); al=np.arange(-LP,LP+1); z[:,al%4096]=C; return np.abs(np.fft.ifft(z,axis=1)*4096).max(1)+(np.abs(C)*al**2).sum(1)*(np.pi/4096)**2/2
nod=P["nodes"]; done=0
for c in range(len(nod)-1):
    if nod[c]<2-1e-9 or (SET=="A" and nod[c]>139/4.9-.5): continue
    A,E=nod[c],(nod[c+1]-nod[c])/2; cp,cq=[(PL*w30*((2*n30+1)/2)[:,None])@P[z][c] for z in "pq"]; lp,lq=supn(cp),supn(cq); dn=n30*(n30+1)/2.; ev=lambda C: (lambda x: np.polynomial.legendre.legval(x,C))
    region(ev(cp),ev(cq),lambda x,d: (min(d*(lp@dn),2*lp[1:].sum()),min(d*(lq@dn),2*lq[1:].sum())),lambda a,e: mu(A+E*(1+a),A+E*(1+e)),-1.,1.,"r=%.1f"%A); done+=1
# r>=44: series, F=F0(wave train)+rest; mu_j(r)=max(n/r+j/r,0)^2 with n/r>=lm(1-10.5/r): grows with r as long as it is below lm^2
N=int(S["N"]); Q=S["Q"][:,0]; mq=np.arange(-N,N+1); g=2048; Kq=1/(1-1j*om*mq); T=lambda c:(np.fft.ifft(np.r_[c[N:],np.zeros(g-len(c)),c[:N]])*g).real; R0=44.; f=lambda u,v:(((1-2*u)*(u-(v+.05)/.8)+u*(1-u))/.03,-u*(1-u)/.024)
u0,v0=T(Q[0]),T(Q[0]*Kq); du=sum(np.abs(Q[q]).sum()*R0**-q for q in range(1,19)); dv=sum(np.abs(Q[q]*Kq).sum()*R0**-q for q in range(1,19)); a0,q0=f(u0,v0); F=[np.fft.fft(z)/g for z in (a0,q0)]
wv=u0-(v0+.05)/.8; dp=(np.abs(-2*wv+2*(1-2*u0)).max()*1.01*du+np.abs((1-2*u0)/.8).max()*1.01*dv+3*du*du+3*du*dv)/.03; dq=(np.abs(1-2*u0).max()*1.01*du+du*du)/.024; al=np.arange(-LP,LP+1); fp,fq=[z[al%g] for z in F]; cut=sum(np.abs(z).sum()-np.abs(z[al%g]).sum() for z in F)
if SET=="B": print("r>=44: distance to the wave train potentials %.3f %.3f, cut %.1e"%(dp,dq,cut))
if SET=="B": region(lambda x: fp,lambda x: fq,lambda x,d: (dp+cut,dq+cut),lambda a,e: np.minimum(np.maximum(lm*(1-10.5/R0)+j/R0,0)**2,(lm*(1-10.5/R0)+0*j)**2),-1.,1.,"r>=44")
# r<2: n>=96
m2=min((max(96+q,0)**2/4.-p0**2*(1+1/th)-.1+om*max(-q,0)*min(1.,-q/12)-om/2) for q in range(-400,1)); ok1=m2-(fu+fv/.9)*s2>c0
# modes |j|>J (there |b_j|=1): the diagonal is at least mo; the coupling, at most fs, is taken off on both sides (rows |j|>J-LP of the finite matrix and these modes)
mo=om*(J+1)-om/2-p0**2*(1+1/th)-.1; ok2=mo-2*(fu+fv/.9)*s2>c0
print("r<2: least diagonal %.1f; modes |j|>%d: %.1f; bound of F times sqrt2: %.1f"%(m2,J,mo,(fu+fv/.9)*s2))
th_=1-th; y=np.sqrt(2)/c0; Dy=np.sqrt(2/(4*c0*th_)); w=1.5; com=2*1.5/w*(Dy+eta*y)+(6/w**2+1.5/w/14.)*y
gap=3.5 if SET=="A" else 2.
print("RESULT energy %s: c=%.2f, |y|<=%.3f|g|, |D y|<=%.3f|g|; commutator with gap %.1f: %.5f; %d cells, %d matrices, %.0f s: %s"%(SET,c0,y,Dy,gap,com*np.exp(-gap*tau),done,tot,time.time()-t0,"PASS" if ok1 and ok2 else "FAIL"))
