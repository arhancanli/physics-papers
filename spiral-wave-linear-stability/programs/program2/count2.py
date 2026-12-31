"""SECOND PROGRAM, counting, last step (31 Dec 2026, joint form of 8.3): from the stored arrays of the solutions x_i=(y_i,s_i) of B(lam_i)x=(0,c) at m nodes lam_i of the edge of Omega_n:
  no: nodes, S: s_i (p x p), R: norms of the residuals (columns, with the error of the border rows), YG[i,j]: p x p matrix of <y_i^a,y_j^b>, G1,G2: p x p Gram matrices of the divided differences D1=sum w_i y_i, D2=sum w_i K_i y_i.
For a unit vector e and c=S~^{-1}e the function x~(lam)c has the s-part e and B(lam)x~c=(0,c)+error, so |(S-S~)S~^{-1}|<= CS*( |S~^{-1}| |sum |l_i|R_i| + |W|(|D1 S~^{-1}|+10.46/.9|D2 S~^{-1}|) + DP |y~ S~^{-1}| ) =: t. If t<1 on the whole edge: S=(1+X)S~, |X|<1, same winding number of det.
Whole edge, not sample points: on a piece [x_k,x_k+1] of length h, T=S~(x_k)^{-1}: |(S~-S~_k)T|<=st:=|(S~_{k+1}-S~_k)T|+h^2/8 sup|S~''||T|; every other polynomial F: |F T|<=larger end value+h^2/8 sup|F''||T|; and |S~^{-1}..|: factor 1/(1-st). Second derivatives from the Taylor
coefficients about the centre. st<1 also makes the principal value of arg det(S~_{k+1}T) the true change (p<=2). At lam0=0 the operator has a kernel: sigma_min(S~(0)) must be below ZERO times the least singular value on the edge (binds the data to omega; not used in the proof).
usage: count2.py ARRAYS.npz n CS DPOT [pieces a side]"""
import sys, numpy as np
UP=1+1e-6; ZERO=1e-3
def rect(n): y0,y1=(-.3,.3) if n==0 else (-.35,.3); return [complex(.25,y1),complex(-.1,y1),complex(-.1,y0),complex(.25,y0)]
def nrm(X): return np.sqrt(np.maximum(np.linalg.eigvalsh((X+np.conj(np.swapaxes(X,-1,-2)))/2)[...,-1],0))*UP
def count(z,n,CS,DP,P=6000,say=print):
    no,S,R,YG,G1,G2=[z[k] for k in ("no","S","R","YG","G1","G2")]; m,p=len(no),S.shape[1]; cor=rect(n); cen=(cor[0]+cor[2])/2; H=abs(cor[0]-cen); w=np.array([1/np.prod(a-np.delete(no,i)) for i,a in enumerate(no)])
    def lag(x):                                            # l_i(x) without division, W(x)
        d=x[:,None]-no[None]; a=np.cumprod(np.c_[np.ones(len(x)),d],axis=1); b=np.cumprod(np.c_[np.ones(len(x)),d[:,::-1]],axis=1)[:,::-1]; return a[:,:-1]*b[:,1:]*w[None],a[:,-1]
    K=256; e=np.exp(2j*np.pi*np.arange(K)/K); l,W=lag(cen+H*e); C=np.fft.fft(l,axis=0)[:m]/K; Cw=np.fft.fft(W)[:m+1]/K; k=np.arange(m+1.); kk=k*(k-1)/H**2      # Taylor coefficients times H^k
    fr=lambda X: np.sqrt(np.abs(np.trace(X,axis1=-2,axis2=-1))); S2=(kk[:m]*np.linalg.norm(np.einsum("ki,iab->kab",C,S),axis=(1,2))).sum()*UP; Y2=(kk[:m]*fr(np.einsum("ki,ijab,kj->kab",C.conj(),YG,C,optimize=True))).sum()*UP; L2=kk[:m]@np.abs(C)*UP; W2=(kk*np.abs(Cw)).sum()*UP; WM=max(np.abs(lag(a+(b-a)*np.arange(400)/400)[1]).max() for a,b in zip(cor,cor[1:]+cor[:1])); P=int(max(P,np.ceil(np.sqrt(W2/(.24*WM))*max(abs(b-a) for a,b in zip(cor,cor[1:]))))); assert P<200000      # pieces so short that h^2/8 sup|W''| is below .03 max|W|
    worst=dict(t=0.); wind=0.; big=st_=Tm=0.; ex=0.
    for a,b,k0 in [(a,b,k0) for a,b in zip(cor,cor[1:]+cor[:1]) for k0 in range(0,P,3000)]:
        x=a+(b-a)*np.arange(k0,min(P,k0+3000)+1)/P; h=abs(b-a)/P; q=h*h/8; l,W=lag(x); s=np.einsum("ki,iab->kab",l,S); Y=np.einsum("kiab,ki->kab",np.einsum("ki,ijab->kjab",l.conj(),YG,optimize=True),l); T=np.linalg.inv(s); Tn=np.linalg.norm(T,ord=2,axis=(1,2))*UP; T0,Tn=T[:-1],Tn[:-1]; TH=np.conj(np.swapaxes(T0,1,2))
        E=(s[1:]-s[:-1])@T0; st=np.linalg.norm(E,ord=2,axis=(1,2))*UP+q*S2*Tn; yT=np.maximum(nrm(TH@Y[:-1]@T0),nrm(TH@Y[1:]@T0))+q*Y2*Tn; Wm=np.maximum(np.abs(W[:-1]),np.abs(W[1:]))*UP+q*W2; lm=np.maximum(np.abs(l[:-1]),np.abs(l[1:]))*UP+q*L2
        A=np.linalg.norm(lm@R,axis=1)*Tn; B=Wm*(nrm(TH@G1@T0)+10.46/.9*nrm(TH@G2@T0)); D=DP*yT; t=CS*(A+B+D)/(1-st); i=int(t.argmax()); wind+=np.angle(np.linalg.det(s[1:]@T0)).sum(); st_=max(st_,st.max()); Tm=max(Tm,Tn.max()); assert st.max()<1
        if t[i]>worst["t"]: worst=dict(t=t[i],lam0=complex(np.round(x[i],4)),residuals=CS*A[i],interpolation=CS*B[i],potentials=CS*D[i],inv=Tn[i])
        ex=max(ex,(CS*(np.linalg.norm(lm@R,axis=1)*Tn+B+DP*np.sqrt(np.abs(np.trace(Y[:-1],axis1=1,axis2=2)))*Tn)).max()); big=max(big,(((.95*(1-st)/CS-A-B)/yT)).min()*-1) if big else -(((.95*(1-st)/CS-A-B)/yT)).min()
    l0=lag(np.array([0j]))[0]; sv=np.linalg.svd(np.einsum("ki,iab->ab",l0,S))[1]; wn=wind/2/np.pi; ok=abs(wn-1)<1e-9 and worst["t"]<.95 and sv[-1]*Tm<ZERO
    say("joint bound of |(S-S~)S~^-1| on the whole edge (%d pieces a side): %.4f at lam0=%s (parts: residuals %.4f, interpolation %.1e, potentials %.4f; |S~^-1| %.1f); largest step %.4f; old split form %.3f; largest admissible DPOT %.2e; singular values of S~(0): %s"%(P,worst["t"],worst["lam0"],worst["residuals"],worst["interpolation"],worst["potentials"],worst["inv"],st_,ex,-big,[float('%.2e'%x) for x in sv]))
    return ok,wn,worst["t"]
if __name__=="__main__":
    z=np.load(sys.argv[1]); n,CS,DP=int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]); ok,wn,t=count(z,n,CS,DP,int(sys.argv[5]) if len(sys.argv)>5 else 6000); print("RESULT count2 n=%d CS=%g DPOT=%.3g: winding number %.9f, joint bound %.4f: %s"%(n,CS,DP,wn,t,"PASS" if ok else "FAIL"))
