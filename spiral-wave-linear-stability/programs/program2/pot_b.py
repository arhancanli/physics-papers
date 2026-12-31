"""SECOND PROGRAM for (F2), DPOT and the allowance of the tail (31 Dec 2026), written from section 6a of the claim, not from pot_a.py: Chebyshev coefficients in r on pieces of length <=1/8 (|T_n|<=1), also on the disk; the coefficients of u, not of f_u, are bounded and multiplied by convolution of moduli
where that is enough; the change of f_u, f_v with om through their exact derivative (polynomial in r and theta) instead of a Lipschitz constant. usage: pot_b.py SOL SER_FULL"""
import sys, os, numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from core2 import Background, zer, herm, Lg
bg=Background(sys.argv[1]); s=np.load(sys.argv[2]); om=bg.om; assert om==1.3660379085573; z=bg.z; m=bg.m; g=1024; km=1/(1-1j*om*m); dk=1j*m*km**2; a_,b_,ep=.8,.05,.03; DO,Z0=3e-10,1.45e-8
def cheb(F): n=len(F); k=np.arange(n); return np.cos(np.pi*np.outer(k,k+.5)/n)@F*(2-(k==0))[:,None]/n                                  # coefficients of the polynomial of degree <n with the values F at cos(pi(i+1/2)/n)
pts=lambda n: np.cos(np.pi*(np.arange(n)+.5)/n); fr=np.abs(np.fft.fftfreq(g,1/g))>54; sup=lambda F: np.abs(cheb(F)).sum()*(1+1e-9)+1e-13
def fields(u,u1):                                          # f_u, f_v and their derivatives in om (u_1 and the change of K), Fourier coefficients, at the given radii
    o=[]
    for c in (u,u*km,u1,u1*km+u*dk): t=np.zeros((len(u),g),complex); t[:,m%g]=c; o.append(np.fft.ifft(t,axis=1)*g)
    U,V,U1,V1=o; w=U-(V+b_)/a_; w1=U1-V1/a_; return [np.fft.fft(f,axis=1)/g for f in (((1-2*U)*w+U*(1-U))/ep,-U*(1-U)/(a_*ep),(-2*U1*w+(1-2*U)*w1+U1*(1-2*U))/ep,-U1*(1-2*U)/(a_*ep))]
def val(c,x): h=(bg.nod[c+1]-bg.nod[c])/2; H=herm(x,h)[0]; f=lambda y,b: H@np.concatenate([y[c],y[c+1]])+np.array([Lg.legval(x,B) for B in bg.B]).T@b[c]; return f(z["y"],z["b"]),f(z["y1"],z["b1"])
R=dict(u1=0.,d=0.,far=0.,u1t=0.,dt=0.,l1=0.); x=pts(27)
def add(u,u1,core,tail):
    p,q,p1,q1=fields(u,u1); S,D=sup(u1),sup(p1)+sup(q1)/.9; R["l1"]=max(R["l1"],sup(u))
    if core: R["u1"]=max(R["u1"],S); R["d"]=max(R["d"],D); R["far"]=max(R["far"],sup(p[:,fr])+sup(q[:,fr])/.9)
    if tail: R["u1t"]=max(R["u1t"],S); R["dt"]=max(R["dt"],D)
for c in range(len(bg.nod)-1):
    L=bg.nod[c+1]-bg.nod[c]; k=int(round(L*8))
    for i in range(k): add(*val(c,-1+(2*i+1+x)/k),bg.nod[c]<44-1e-9,bg.nod[c+1]>29)
x=pts(90); Z=lambda r,d: np.array([sum(d[a,i]*zer(mm,i,r)[0] for i in range(nj)) if nj else 0*r for a,(mm,nj) in enumerate(zip(m,z["nj"]))]).T
for i in range(4): r=(i+(1+x)/2)/4; add(Z(r,z["d"]),Z(r,z["d1"]),True,False)          # disk: polynomials in r of degree <=88
lip=(168.4+45.9)+45.9*(1+1/.9)                               # second derivatives on [-.05,1.05]^2 for the part z (sup norm)
F2=Z0+DO*(R["u1"]+R["l1"]/(2*om)); K=DO*1.01*10.42*max(j/abs(complex(.9,max(om*j-om/2,0)))**2 for j in range(1,60))+DO*59; op=lip*Z0+DO*R["d"]*1.001+K; D2=op+R["far"]+1e-9
print("r<=44: derivative of u in om <=%.1f (sum of coefficients), of f_u,f_v/.9 <=%.0f; (F2) %.3e; change of P %.3e; coefficients |l|>54 %.2e; DPOT of program 2 without quadrature %.3e, of program 1 with tables 6.1e-6: %.3e"%(R["u1"],R["d"],F2,op,R["far"],D2,op+6.1e-6))
# tail: the three norms of A_t from the equation, by iteration instead of the root of the quadratic
D0=3.2; Zl=100.
for _ in range(200): Zl=1.5+1.6*np.sqrt(D0*Zl)+(1.9+.1+20.76+10.42/.9)*D0
Zl*=1+1e-9; Ju=(Zl+.6831*D0)/om; Jd=(40*Ju*Zl)**.5; q=np.arange(19.); e=3e-10; pw=lambda X: sum(X[:,l]*e**l for l in range(1,X.shape[1])); w=60.**-q; dU=(w*(pw(np.abs(s["Q"]).sum(2))+s["r0"])).sum(); aa=pw(np.abs(s["a"]))+s["ra"]; dA=(w*aa).sum(); dB=(w*aa*q).sum()/60; Np=int(s["N"]); Up=(np.abs(s["Q"][:,0])@np.abs(np.arange(-Np,Np+1.))*w).sum()
turn=Ju*(3.2*dA+1.5*dA+dB+dA/60+DO)+2*dA*Jd+1600*dA**2*D0+D0*DO*10.42*40/.81; out=lip*(Z0+2*dU+2.2*dA*Up); inn=1.2e-4+lip*Z0+DO*R["dt"]*1.001; T=turn+D0*max(out,inn); print("tail: |Lap A_t|<=%.1f |J A_t|<=%.1f |J d_r A_t|<=%.1f, change of a %.2e, of U at fixed angle %.2e; turning %.2e; potentials [29,60] %.3e, beyond %.2e; allowance %.3e"%(Zl,Ju,Jd,dA,dU,turn,inn,out,T)); en=1.4143*(max(out,inn-1.2e-4)); ok=F2<4e-8 and D2<1.7e-5 and op+6.1e-6<2e-5 and T<4.5e-4 and en<1e-4
print("RESULT pot_b: (F2) %.2e<4e-8, DPOT %.3e<2e-5, %.3e<1.7e-5, tail %.3e<4.5e-4, energy %.1e<1e-4: %s"%(F2,op+6.1e-6,D2,T,en,"PASS" if ok else "FAIL"))
